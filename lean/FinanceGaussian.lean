import Mathlib

/-! Gaussian lifting and the zero-sum test, for the symmetric-body problem. Standalone core. -/

noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ENNReal RealInnerProductSpace MatrixOrder
namespace FinanceProof
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Col (d : ℕ) := Fin d → ℝ
abbrev Three (d : ℕ) := (V d × V d) × V d

def rankOne (v : Col d) : Mat d := vecMulVec v v

def coord (v : Col d) (x : V d) : ℝ := v ⬝ᵥ x.ofLp

def quad (Q : Mat d) (x : V d) : ℝ := x.ofLp ⬝ᵥ Q *ᵥ x.ofLp

def gauss (Q : Mat d) (x : V d) : ℝ := Real.exp (-quad Q x)

lemma rank_psd (v : Col d) : (rankOne v).PosSemidef := by
  simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star v

lemma pd_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) {t : ℝ} (ht : 0 ≤ t) :
    (Q + t • rankOne v).PosDef := hQ.add_posSemidef ((rank_psd v).smul ht)

lemma rank_eq (v : Col d) :
    rankOne v = replicateCol Unit v * replicateRow Unit v := by
  ext i j
  simp [rankOne, vecMulVec_apply, Matrix.mul_apply]

lemma det_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) (t : ℝ) :
    (Q + t • rankOne v).det = Q.det + t * ((Q + rankOne v).det - Q.det) := by
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)
  have he : t • rankOne v = (replicateCol Unit (t • v)) * replicateRow Unit v := by
    ext i j
    simp [rankOne, vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  have hc : replicateCol Unit (t • v) = t • replicateCol Unit v := by
    ext i j
    rfl
  rw [he, rank_eq, det_add_replicateCol_mul_replicateRow hu,
    det_add_replicateCol_mul_replicateRow hu, hc, Matrix.mul_smul, det_unique (n := Unit), det_unique (n := Unit)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

lemma quad_update (Q : Mat d) (v : Col d) (t : ℝ) (x : V d) :
    quad (Q + t • rankOne v) x = quad Q x + t * (coord v x)^2 := by
  rw [quad, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have he : rankOne v *ᵥ x.ofLp = coord v x • v := by
    ext i
    simp only [rankOne, mulVec, dotProduct, vecMulVec_apply, coord, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm x.ofLp v]
  simp [quad,coord,pow_two]

lemma quad_gram (B : Mat d) (x : V d) :
    quad (Bᵀ * B) x = ‖(Matrix.toLpLin 2 2 B) x‖^2 := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    toLpLin_apply]
  simp

lemma quad_eye (x : V d) : quad (1 : Mat d) x = ‖x‖^2 := by
  rw [quad, one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma quad_smul (a : ℝ) (Q : Mat d) (x : V d) :
    quad (a • Q) x = a * quad Q x := by
  rw [quad, smul_mulVec, dotProduct_smul, smul_eq_mul, quad]

lemma gram {Q : Mat d} (hQ : Q.PosDef) :
    ∃ B : Mat d, Q = Bᵀ * B ∧ B.det ≠ 0 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  have he : Q = Bᵀ * B := by simpa [Matrix.star_eq_conjTranspose] using hB
  refine ⟨B,he,fun hz => ?_⟩
  have hd := hQ.det_pos
  rw [he, det_mul, hz, mul_zero] at hd
  exact lt_irrefl _ hd

def scaleConst (d : ℕ) : ℝ := (∫ x : V d, Real.exp (-(‖x‖^2)))^2

lemma integral_std_pos (d : ℕ) :
    0 < ∫ x : V d, Real.exp (-(‖x‖^2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := V d) (b := 1) one_pos
  simp only [neg_one_mul, div_one] at h
  rw [h]
  positivity

lemma scaleConst_pos (d : ℕ) : 0 < scaleConst d :=
  pow_pos (integral_std_pos d) 2

lemma gaussian_change (B : Mat d) (hB : B.det ≠ 0) :
    (∫ x : V d, gauss (Bᵀ * B) x) =
      |B.det|⁻¹ * ∫ x : V d, Real.exp (-(‖x‖^2)) := by
  let L : V d →ₗ[ℝ] V d := Matrix.toLpLin 2 2 B
  have hL : LinearMap.det L = B.det := LinearMap.det_toLpLin 2 B
  have hc := L.continuous_of_finiteDimensional
  have hmeas := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (V d)) (f := L) (hL.trans_ne hB)
  have he : Continuous (fun x : V d => Real.exp (-(‖x‖^2))) :=
    by fun_prop
  simp only [gauss,quad_gram]
  change (∫ x, Real.exp (-(‖L x‖^2))) = _
  rw [← integral_map hc.measurable.aemeasurable he.aestronglyMeasurable, hmeas, hL,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

lemma gaussian_factor {Q : Mat d} (hQ : Q.PosDef) :
    Q.det * (∫ x, gauss Q x)^2 = scaleConst d := by
  obtain ⟨B, rfl, hB⟩ := gram hQ
  rw [gaussian_change B hB, det_mul, det_transpose, mul_pow, inv_pow, sq_abs, scaleConst]
  field_simp

lemma gauss_integrable {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (gauss Q) := by
  by_contra hi
  have h := gaussian_factor hQ
  rw [integral_undef hi, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at h
  exact (scaleConst_pos d).ne h

def horizontal (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1 + r • p.2, p.2)
def vertical (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1, p.2 + r • p.1)

lemma horizontal_mp (d : ℕ) (r : ℝ) : MeasurePreserving (horizontal d r) := by
  have hm : Measurable (horizontal d r) := by unfold horizontal; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hm hs),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun y => measure_preimage_add_right volume (r • y)
    ((fun x => (x,y)) ⁻¹' s)

lemma vertical_mp (d : ℕ) (r : ℝ) : MeasurePreserving (vertical d r) := by
  have hm : Measurable (vertical d r) := by unfold vertical; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply (hm hs),
    Measure.prod_apply hs]
  exact lintegral_congr fun x => measure_preimage_add_right volume (r • x)
    (Prod.mk x ⁻¹' s)

def rotate (d : ℕ) (b : ℝ) (p : V d × V d) : V d × V d :=
  ((- (1/2 : ℝ)) • p.1 + b • p.2, (-b) • p.1 + (- (1/2 : ℝ)) • p.2)

lemma rotate_mp (d : ℕ) {b : ℝ} (hb : b^2 = 3/4) :
    MeasurePreserving (rotate d b) := by
  have e : rotate d b =
      horizontal d (2*b) ∘ vertical d (-b) ∘ horizontal d (2*b) := by
    funext p
    simp only [Function.comp_apply, horizontal, vertical, rotate]
    have h3 : b^3 = 3/4*b := by rw [pow_succ, hb]
    apply Prod.ext
    · dsimp only
      match_scalars <;> nlinarith
    · dsimp only
      match_scalars <;> nlinarith
  rw [e]
  exact (horizontal_mp d _).comp ((vertical_mp d _).comp (horizontal_mp d _))

def rotateCol (d : ℕ) (b : ℝ) : Three d → Three d := Prod.map (rotate d b) id

lemma rotateCol_mp (d : ℕ) {b : ℝ} (hb : b^2 = 3 / 4) :
    MeasurePreserving (rotateCol d b) :=
  (rotate_mp d hb).prod (MeasurePreserving.id volume)

def threeG (Q : Mat d) (p : Three d) : ℝ :=
  gauss Q p.1.1 * gauss Q p.1.2 * gauss Q p.2

lemma quad_expand (Q : Mat d) (x y : V d) (a b : ℝ) :
    quad Q (a • x + b • y) =
      a^2 * quad Q x + b^2 * quad Q y +
      (a*b) * ((x.ofLp ⬝ᵥ Q *ᵥ y.ofLp) + (y.ofLp ⬝ᵥ Q *ᵥ x.ofLp)) := by
  change (a • x.ofLp + b • y.ofLp) ⬝ᵥ Q *ᵥ (a • x.ofLp + b • y.ofLp) = _
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct,
    mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

lemma gauss_rotate (Q : Mat d) {b : ℝ} (hb : b^2 = 3/4) (p : Three d) :
    threeG Q (rotateCol d b p) = threeG Q p := by
  simp only [threeG, gauss, rotateCol, Prod.map, rotate, id_eq, ← Real.exp_add]
  congr 1
  rw [quad_expand, quad_expand, neg_sq b, hb]
  ring

lemma threeG_integrable {Q : Mat d} (hQ : Q.PosDef) : Integrable (threeG Q) := by
  have h := gauss_integrable hQ
  exact (h.mul_prod h).mul_prod h

lemma threeG_integral (Q : Mat d) (f : V d → ℝ) :
    (∫ p : Three d, threeG Q p * f p.1.1) =
    (∫ x, gauss Q x * f x) * (∫ x, gauss Q x)^2 := by
  have h :
      (fun p : Three d => threeG Q p * f p.1.1) =
      (fun p : Three d => (gauss Q p.1.1 * f p.1.1 * gauss Q p.1.2) * gauss Q p.2) := by
    funext p
    unfold threeG
    ring
  rw [h, Measure.volume_eq_prod (V d × V d) (V d),
    integral_prod_mul (fun w : V d × V d => gauss Q w.1 * f w.1 * gauss Q w.2)
      (gauss Q), Measure.volume_eq_prod (V d) (V d),
    integral_prod_mul (fun x : V d => gauss Q x * f x) (gauss Q)]
  ring

def Small (f : V d → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

lemma small_mul {f : V d → ℝ} (hf : Small f) {g : V d → ℝ}
    (hg : Integrable g) : Integrable (fun x => g x * f x) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hg.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma small_col {f : V d → ℝ} (hf : Small f) {G : Three d → ℝ}
    (hG : Integrable G) : Integrable (fun p => G p * f p.1.1) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hG.mul_bdd (hm.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC p.1.1)

/-- Equality of the first-column marginal and invariance under the two relevant rotations.
The functions here may be signed. -/
structure Lift (f : V d → ℝ) (G : Three d → ℝ) : Prop where
  int_s : Integrable f
  int_l : Integrable G
  rot : ∀ b : ℝ, b^2 = 3/4 → ∀ p, G (rotateCol d b p) = G p
  first : ∀ F : V d → ℝ, Small F →
    (∫ p : Three d, G p * F p.1.1) = scaleConst d * ∫ x, f x * F x

lemma gauss_lift {Q : Mat d} (hQ : Q.PosDef) :
    Lift (gauss Q) (fun p => Q.det * threeG Q p) := by
  refine ⟨gauss_integrable hQ, (threeG_integrable hQ).const_mul _, ?_, ?_⟩
  · intro b hb p
    rw [gauss_rotate Q hb p]
  · intro F _
    simp only [mul_assoc Q.det, integral_const_mul, threeG_integral]
    rw [← gaussian_factor hQ]
    ring

lemma Lift.add {f g : V d → ℝ} {G H : Three d → ℝ} (hf : Lift f G) (hg : Lift g H) :
    Lift (fun x => f x + g x) (fun p => G p + H p) := by
  refine ⟨hf.int_s.add hg.int_s, hf.int_l.add hg.int_l, ?_, ?_⟩
  · intro b hb p
    rw [hf.rot b hb p, hg.rot b hb p]
  · intro F hF
    simp only [add_mul]
    rw [integral_add (small_col hF hf.int_l) (small_col hF hg.int_l),
      integral_add (small_mul hF hf.int_s) (small_mul hF hg.int_s),
      hf.first F hF, hg.first F hF, mul_add]

lemma Lift.neg {f : V d → ℝ} {G : Three d → ℝ} (hf : Lift f G) :
    Lift (fun x => -f x) (fun p => -G p) := by
  refine ⟨hf.int_s.neg, hf.int_l.neg, ?_, ?_⟩
  · intro b hb p
    rw [hf.rot b hb p]
  · intro F hF
    simp only [neg_mul, integral_neg, hf.first F hF, mul_neg]

def Good (F : V d → ℝ) : Prop :=
  ∀ x y z, x + y + z = 0 → 0 ≤ F x + F y + F z

lemma rotate_sum (b : ℝ) (p : Three d) :
    p.1.1 + (rotateCol d b p).1.1 + (rotateCol d (-b) p).1.1 = 0 := by
  simp only [rotateCol, Prod.map, rotate]
  module

lemma Lift.nonneg {f : V d → ℝ} {G : Three d → ℝ} (hl : Lift f G)
    (hp : ∀ p, 0 ≤ G p) {F : V d → ℝ} (hF : Small F) (h : Good F) :
    0 ≤ ∫ x, f x * F x := by
  let b : ℝ := Real.sqrt (3 / 4)
  have hb : b^2 = 3/4 := Real.sq_sqrt (by norm_num)
  have hn : (-b)^2 = 3/4 := by rw [neg_sq,hb]
  let W (p : Three d) := G p * F p.1.1
  have hi : Integrable W := small_col hF hl.int_l
  have he (r : ℝ) (hr : r^2 = 3/4) :
      (∫ p, W (rotateCol d r p)) = ∫ p, W p := by
    have hm := rotateCol_mp d hr
    have ha : AEStronglyMeasurable W (volume.map (rotateCol d r)) := by
      rw [hm.map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable ha, hm.map_eq]
  have hi1 : Integrable (fun p => W (rotateCol d b p)) :=
    (rotateCol_mp d hb).integrable_comp_of_integrable hi
  have hi2 : Integrable (fun p => W (rotateCol d (-b) p)) :=
    (rotateCol_mp d hn).integrable_comp_of_integrable hi
  have hi3 : Integrable (fun p => W p + W (rotateCol d b p)) := hi.add hi1
  have hsum : 0 ≤ ∫ p, W p + W (rotateCol d b p) + W (rotateCol d (-b) p) := by
    apply integral_nonneg
    intro p
    change 0 ≤ W p + W (rotateCol d b p) + W (rotateCol d (-b) p)
    unfold W
    rw [hl.rot b hb p, hl.rot (-b) hn p, ← mul_add, ← mul_add]
    exact mul_nonneg (hp p) (h _ _ _ (rotate_sum b p))
  rw [integral_add hi3 hi2, integral_add hi hi1, he b hb, he (-b) hn] at hsum
  have hnw : 0 ≤ ∫ p, W p := by linarith
  have hmul : 0 ≤ scaleConst d * ∫ x, f x * F x := (hl.first F hF) ▸ hnw
  exact nonneg_of_mul_nonneg_right hmul (scaleConst_pos d)

end FinanceProof
end

#print axioms FinanceProof.gaussian_factor
#print axioms FinanceProof.det_update
#print axioms FinanceProof.gauss_lift
#print axioms FinanceProof.Lift.nonneg
