import Mathlib

/-! Gaussian test inequality on every nonempty closed symmetric convex set. -/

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

/-- An exponential sum together with the sum obtained by weighting each term
by its nonnegative rate. Coefficients of the original sum may be negative. -/
inductive ExpPair : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | atom (a : ℝ) (ha : 0 ≤ a) : ExpPair (fun t => Real.exp (-(a*t)))
      (fun t => a * Real.exp (-(a*t)))
  | add {f g F G : ℝ → ℝ} : ExpPair f F → ExpPair g G →
      ExpPair (fun t => f t + g t) (fun t => F t + G t)
  | neg {f F : ℝ → ℝ} : ExpPair f F → ExpPair (fun t => -f t) (fun t => -F t)

lemma ExpPair.shift {f F : ℝ → ℝ} (h : ExpPair f F) (a : ℝ) (ha : 0 ≤ a) :
    ExpPair (fun t => Real.exp (-(a*t)) * f t)
      (fun t => Real.exp (-(a*t)) * (a*f t + F t)) := by
  induction h with
  | atom b hb =>
    convert! ExpPair.atom (a+b) (add_nonneg ha hb) using 1
    · funext t
      rw [← Real.exp_add, add_mul, neg_add]
    · funext t
      rw [← add_mul, mul_left_comm, ← Real.exp_add, add_mul a b t, neg_add]
  | add _ _ ih jk =>
    convert! ih.add jk using 1 <;> funext t <;> ring
  | neg _ ih =>
    convert! ih.neg using 1 <;> funext t <;> ring

def cutoff (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(a*t)))^(n+1)

def rate (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ)+1) * a * Real.exp (-(a*t)) * (1-Real.exp (-(a*t)))^n

lemma cutoff_pair (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ExpPair (cutoff a n) (rate a n) := by
  induction n with
  | zero =>
    convert! ExpPair.atom a ha using 1 <;> funext t <;> simp [cutoff,rate]
  | succ n ih =>
    convert! (ih.add (ExpPair.atom a ha)).add (ih.shift a ha).neg using 1
    · funext t
      simp only [cutoff, pow_succ]
      ring
    · funext t
      simp only [cutoff, rate, Nat.cast_succ, pow_succ]
      ring

lemma cutoff_range {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < cutoff a n t ∧ cutoff a n t ≤ 1 ∧ 0 ≤ rate a n t := by
  have he : 0 ≤ 1 - Real.exp (-(a*t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht)))
  have ht1 : 1 - Real.exp (-(a*t)) < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨sub_pos.mpr (pow_lt_one₀ he ht1 (Nat.succ_ne_zero n)),
    sub_le_self _ (pow_nonneg he _), ?_⟩
  unfold rate
  positivity

def dotSq (v : Col d) (x : V d) : ℝ := (coord v x)^2

def tot (v : Col d) (p : Three d) : ℝ :=
  dotSq v p.1.1 + dotSq v p.1.2 + dotSq v p.2

lemma tot_nonneg (v : Col d) (p : Three d) : 0 ≤ tot v p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

lemma gauss_update (Q : Mat d) (v : Col d) (a : ℝ) (x : V d) :
    gauss (Q + a • rankOne v) x = gauss Q x * Real.exp (-(a * dotSq v x)) := by
  rw [gauss, quad_update, neg_add, Real.exp_add, gauss, dotSq]

lemma threeG_update (Q : Mat d) (v : Col d) (a : ℝ) (p : Three d) :
    threeG (Q + a • rankOne v) p = threeG Q p * Real.exp (-(a * tot v p)) := by
  simp only [threeG, gauss, quad_update, ← Real.exp_add, tot, dotSq]
  congr 1
  ring

lemma threeG_nonneg (Q : Mat d) (p : Three d) : 0 ≤ threeG Q p := by
  unfold threeG gauss
  positivity

/-- The same factors W and D give the lift for every positive definite background Q. -/
structure Background (f : V d → ℝ) (W : Three d → ℝ) (D : Three d → Mat d) : Prop where
  pos : ∀ p, 0 ≤ W p
  psd : ∀ p, (D p).PosSemidef
  rep : ∀ Q : Mat d, Q.PosDef → Lift (fun x => gauss Q x * f x)
    (fun p => (Q + D p).det * W p * threeG Q p)

lemma bg_one (d : ℕ) : Background (d := d) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun _ => zero_le_one, fun _ => PosSemidef.zero, ?_⟩
  intro Q hQ
  simpa using gauss_lift hQ

lemma Background.extend {f : V d → ℝ} {W : Three d → ℝ} {D : Three d → Mat d}
    (B : Background f W D) {Q : Mat d} (hQ : Q.PosDef) (v : Col d)
    {g j : ℝ → ℝ} (hg : ExpPair g j) :
    Lift (fun x => gauss Q x * f x * g (dotSq v x))
      (fun p => ((Q + D p).det * g (tot v p) +
        ((Q + D p + rankOne v).det - (Q + D p).det) * j (tot v p)) * W p * threeG Q p) := by
  induction hg with
  | atom a ha =>
    convert! B.rep _ (pd_update hQ v ha) using 1
    · funext x
      rw [gauss_update]
      ring
    · funext p
      rw [threeG_update, add_right_comm Q (a • rankOne v) (D p),
        det_update (hQ.add_posSemidef (B.psd p))]
      ring
  | add _ _ ih jk =>
    convert! ih.add jk using 1 <;> funext x <;> ring
  | neg _ ih =>
    convert! ih.neg using 1 <;> funext x <;> ring

def Can (f : V d → ℝ) : Prop := ∃ W D, Background f W D

lemma can_one (d : ℕ) : Can (d := d) (fun _ => 1) := ⟨_, _, bg_one d⟩

lemma Can.factor {f : V d → ℝ} (hc : Can f) (v : Col d) {g j : ℝ → ℝ}
    (hg : ExpPair g j) (hp : ∀ t : ℝ, 0 ≤ t → 0 < g t ∧ 0 ≤ j t) :
    Can (fun x => f x * g (dotSq v x)) := by
  obtain ⟨W, D, B⟩ := hc
  let r (p : Three d) := j (tot v p) / g (tot v p)
  have hr (p : Three d) : 0 ≤ r p := by
    obtain ⟨h1,h2⟩ := hp _ (tot_nonneg v p)
    exact div_nonneg h2 h1.le
  refine ⟨fun p => W p * g (tot v p), fun p => D p + r p • rankOne v, ?_, ?_, ?_⟩
  · intro p
    exact mul_nonneg (B.pos p) (hp _ (tot_nonneg v p)).1.le
  · intro p
    exact (B.psd p).add ((rank_psd v).smul (hr p))
  · intro Q hQ
    convert! B.extend hQ v hg using 1
    · funext x
      exact (mul_assoc _ _ _).symm
    · funext p
      have h0 := (hp _ (tot_nonneg v p)).1
      rw [← add_assoc, det_update (hQ.add_posSemidef (B.psd p))]
      unfold r
      field_simp

lemma Can.cut {f : V d → ℝ} (hc : Can f) (v : Col d) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Can (fun x => f x * cutoff a n (dotSq v x)) :=
  hc.factor v (cutoff_pair a ha n) (fun _ ht =>
    ⟨(cutoff_range ha n ht).1, (cutoff_range ha n ht).2.2⟩)

lemma Can.integrable {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (fun x => gauss Q x * f x) := by
  obtain ⟨W, D, B⟩ := hc
  exact (B.rep Q hQ).int_s

lemma Can.nonneg {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef)
    {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    0 ≤ ∫ x, gauss Q x * f x * F x := by
  obtain ⟨W, D, B⟩ := hc
  refine (B.rep Q hQ).nonneg ?_ hF hg
  intro p
  exact mul_nonneg (mul_nonneg (hQ.add_posSemidef (B.psd p)).det_pos.le (B.pos p))
    (threeG_nonneg Q p)

/-- The extra n in the exponent forces convergence even on the strip boundary. -/
def count (n : ℕ) : ℕ := ⌈Real.exp ((n : ℝ)^2 + n)⌉₊

def damp (n : ℕ) (t : ℝ) : ℝ := cutoff ((n : ℝ)^2) (count n) t

lemma damp_range (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ damp n t ∧ damp n t ≤ 1 := by
  have h := cutoff_range (sq_nonneg (n : ℝ)) (count n) ht
  exact ⟨h.1.le, h.2.1⟩

lemma damp_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    1 - Real.exp (-(n : ℝ)) ≤ damp n t := by
  let a := Real.exp (-((n : ℝ)^2 * t))
  have ha : 0 ≤ 1 - a :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht)))
  have hn : (n : ℝ) ≤ (↑(count n + 1) : ℝ) * a := by
    calc
      (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      _ ≤ Real.exp ((n : ℝ)^2 + n) * a := by
        unfold a
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [Nat.cast_succ]
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  unfold damp cutoff
  apply sub_le_sub_left
  calc
    (1-a)^(count n+1) ≤ Real.exp (-a)^(count n+1) :=
      pow_le_pow_left₀ ha (Real.one_sub_le_exp_neg a) _
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg]; exact neg_le_neg hn

lemma damp_upper {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, damp n t ≤ 3 * Real.exp (-(n : ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2 / (t - 1))] with n hn
  have hn' := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
  have h0 : 0 ≤ (n : ℝ) := by positivity
  let a := Real.exp (-((n : ℝ)^2 * t))
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (zero_le_one.trans ht.le)))
  have hcount : (↑(count n + 1) : ℝ) ≤ 3 * Real.exp ((n : ℝ)^2 + n) := by
    rw [Nat.cast_succ]
    unfold count
    have he : 1 ≤ Real.exp ((n : ℝ)^2 + n) := Real.one_le_exp_iff.mpr (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ)^2 + n)).le]
  calc
    damp n t ≤ (↑(count n + 1) : ℝ) * a := by
      have hs := one_add_mul_le_pow (show -2 ≤ -a by linarith) (count n + 1)
      change 1 - (1 - a) ^ (count n + 1) ≤ _
      rw [sub_eq_add_neg 1 a]
      linarith
    _ ≤ 3 * Real.exp ((n : ℝ)^2 + n) * a :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := by
      unfold a
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hn' h0]

lemma damp_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => damp n t) atTop (𝓝 (if t ≤ 1 then 1 else 0)) := by
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  split_ifs with h
  · have h1 : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => damp_lower n ht h) (fun n => (damp_range n ht).2)
  · refine squeeze_zero' (Eventually.of_forall fun n => (damp_range n ht).1)
      (damp_upper (lt_of_not_ge h)) ?_
    simpa using h0.const_mul 3

/-- Closure under sequential limits of uniformly bounded finite products. -/
inductive Weight : (V d → ℝ) → Prop
  | base {f : V d → ℝ} : Can f → (∀ x, ‖f x‖ ≤ 1) → Weight f
  | lim {f : ℕ → V d → ℝ} {g : V d → ℝ} : (∀ n, Weight (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Weight g

lemma Weight.bound {f : V d → ℝ} (hf : Weight f) (x : V d) : ‖f x‖ ≤ 1 := by
  induction hf with
  | base _ hb => exact hb x
  | lim _ h ih => exact le_of_tendsto' (h x).norm ih

lemma Weight.damped {f : V d → ℝ} (hf : Weight f) (v : Col d) (n : ℕ) :
    Weight (fun x => f x * damp n (dotSq v x)) := by
  induction hf with
  | base hc hb =>
    refine .base (hc.cut v (sq_nonneg (n : ℝ)) (count n)) ?_
    intro x
    obtain ⟨h0,h1⟩ := damp_range n (show 0 ≤ dotSq v x from sq_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ (hb x) h0 h1
  | lim _ h ih =>
    exact .lim ih (fun x => (h x).mul_const _)

def strip (v : Col d) : Set (V d) := {x | dotSq v x ≤ 1}

def Admits (S : Set (V d)) : Prop := Weight (S.indicator (fun _ => (1 : ℝ)))

lemma admits_univ (d : ℕ) : Admits (univ : Set (V d)) := by
  unfold Admits
  rw [Set.indicator_univ]
  exact .base (can_one d) (by simp)

lemma Admits.inter {S : Set (V d)} (hS : Admits S) (v : Col d) : Admits (S ∩ strip v) := by
  unfold Admits at *
  refine .lim (fun n => hS.damped v n) ?_
  intro x
  have h := damp_tendsto (show 0 ≤ dotSq v x from sq_nonneg _)
  convert! h.const_mul (S.indicator (fun _ => (1 : ℝ)) x) using 2
  by_cases hx : x ∈ S <;> by_cases hv : dotSq v x ≤ 1 <;>
    simp [Set.indicator, strip, hx, hv]

lemma Weight.test {f : V d → ℝ} (hf : Weight f) {Q : Mat d} (hQ : Q.PosDef)
    {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    AEStronglyMeasurable (fun x => gauss Q x * f x * F x) volume ∧
    0 ≤ ∫ x, gauss Q x * f x * F x := by
  induction hf with
  | base hc _ =>
    exact ⟨(small_mul hF (hc.integrable hQ)).aestronglyMeasurable, hc.nonneg hQ hF hg⟩
  | @lim f g hw h ih =>
    let U (n : ℕ) (x : V d) := gauss Q x * f n x * F x
    let W (x : V d) := gauss Q x * g x * F x
    have hm (n : ℕ) : AEStronglyMeasurable (U n) volume := (ih n).1
    have ht : ∀ᵐ x ∂volume, Tendsto (fun n => U n x) atTop (𝓝 (W x)) :=
      Eventually.of_forall (fun x => ((h x).const_mul _).mul_const _)
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm ht, ?_⟩
    have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖U n x‖ ≤ ‖gauss Q x * F x‖ := by
      apply Eventually.of_forall
      intro x
      unfold U
      rw [mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hw n).bound x)
    exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence _
      hm (small_mul hF (gauss_integrable hQ)).norm hb ht) fun n => (ih n).2

lemma admits_iInter (v : ℕ → Col d) : Admits (⋂ i, strip (v i)) := by
  let S (n : ℕ) : Set (V d) := {x | ∀ i < n, x ∈ strip (v i)}
  have hS (n : ℕ) : Admits (S n) := by
    induction n with
    | zero => simpa [S] using admits_univ d
    | succ n ih =>
      have he : S (n+1) = S n ∩ strip (v n) := by
        ext x
        simp only [S, mem_ofPred_eq, mem_inter_iff, Nat.forall_lt_succ_right]
      rw [he]
      exact ih.inter _
  unfold Admits at *
  refine .lim hS ?_
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋂ i, strip (v i)
  · apply Eventually.of_forall
    intro n
    have hn : x ∈ S n := fun i _ => mem_iInter.mp hx i
    simp only [indicator_of_mem hx, indicator_of_mem hn]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr hx)
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : x ∉ S n := fun h => hi (h i hn)
    rw [indicator_of_notMem hx, indicator_of_notMem hn']

lemma Admits.gauss_test {S : Set (V d)} (hS : Admits S) (hm : MeasurableSet S)
    {Q : Mat d} (hQ : Q.PosDef) {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    0 ≤ ∫ x in S, gauss Q x * F x := by
  have he : S.indicator (fun x => gauss Q x * F x) =
      fun x => gauss Q x * S.indicator (fun _ => (1 : ℝ)) x * F x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [← integral_indicator hm, he]
  exact (Weight.test hS hQ hF hg).2

lemma coord_inner (v : Col d) (x : V d) :
    coord v x = inner ℝ (WithLp.toLp 2 v : V d) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, coord, dotProduct_comm]
  simp

lemma strip_closed (v : Col d) : IsClosed (strip v) := by
  have h : Continuous (coord v) := by
    simp_rw [show coord v = fun x => inner ℝ (WithLp.toLp 2 v : V d) x from funext (coord_inner v)]
    fun_prop
  exact isClosed_le (h.pow 2) continuous_const

lemma strip_sep {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) {x : V d} (hx : x ∉ K) :
    ∃ v : Col d, K ⊆ strip v ∧ x ∉ strip v := by
  obtain ⟨L, a, hL, hax⟩ := geometric_hahn_banach_closed_point hv hc hx
  obtain ⟨y, hy⟩ := hn
  have hzero : (0 : V d) ∈ K := by
    simpa using hv.midpoint_mem hy ((hs y).mp hy)
  have ha : 0 < a := by simpa using hL 0 hzero
  let w := (InnerProductSpace.toDual ℝ (V d)).symm L
  let v : Col d := a⁻¹ • w.ofLp
  have he (z : V d) : coord v z = L z / a := by
    rw [coord, show v = a⁻¹ • w.ofLp from rfl, smul_dotProduct, smul_eq_mul]
    have h : w.ofLp ⬝ᵥ z.ofLp = L z := by
      change coord w.ofLp z = _
      rw [coord_inner]
      exact InnerProductSpace.toDual_symm_apply
    rw [h, div_eq_inv_mul]
  refine ⟨v, ?_, ?_⟩
  · intro z hz
    change (coord v z)^2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul, abs_le]
    have hneg := hL (-z) ((hs z).mp hz)
    rw [map_neg] at hneg
    exact ⟨by linarith, (hL z hz).le⟩
  · change ¬ (coord v x)^2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he]
    exact not_le_of_gt (lt_of_lt_of_le ((one_lt_div ha).mpr hax) (le_abs_self _))

lemma admits_convex {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) : Admits K := by
  let I := {v : Col d // K ⊆ strip v}
  let U (v : I) := (strip v.val)ᶜ
  obtain ⟨T, hT, he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun v => (strip_closed v.val).isOpen_compl)
  have hzero : K ⊆ strip (0 : Col d) := by
    intro x _
    change (coord 0 x)^2 ≤ 1
    simp [coord]
  let w : I := ⟨0, hzero⟩
  obtain ⟨f, hf⟩ := (hT.insert w).exists_eq_range (insert_nonempty _ _)
  have heq : K = ⋂ i, strip (f i).val := by
    ext x
    constructor
    · exact fun hx => mem_iInter.mpr fun i => (f i).property hx
    · intro hx
      by_contra h
      obtain ⟨v, hK, hnot⟩ := strip_sep hc hv hn hs h
      have hu : x ∈ ⋃ v, U v := mem_iUnion.mpr ⟨⟨v, hK⟩, hnot⟩
      rw [← he] at hu
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hu
      have hj' : j ∈ range f := hf ▸ (show j ∈ insert w T from mem_insert_of_mem w hj)
      obtain ⟨i, rfl⟩ := hj'
      exact hjx (mem_iInter.mp hx i)
  rw [heq]
  exact admits_iInter _

end FinanceProof
end
#print axioms FinanceProof.damp_tendsto
#print axioms FinanceProof.admits_convex
#print axioms FinanceProof.Admits.gauss_test
