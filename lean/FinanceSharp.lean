import FinanceDirections

/-! A standard Euclidean formulation of the common projection law.
The cube witnesses sharpness of the three-dimensional source in all positive dimensions. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace FinanceSharp
open FinanceSym3 FinanceDirections
variable {d m : ℕ}

/-- A random linear map specified by its list of columns. -/
def project (u : V m) (p : Fin m → V d) : V d := ∑ i, u i • p i

lemma project_meas (u : V m) : Measurable (project (d := d) u) := by
  unfold project
  fun_prop

def Represents (m : ℕ) (K : Set (V d)) : Prop :=
  ∃ μ : Measure (Fin m → V d), IsProbabilityMeasure μ ∧
    ∀ u : V m, ‖u‖ = 1 → μ.map (project u) = uniformOn K

lemma represents_three {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) : Represents 3 K := by
  obtain ⟨ν,hν,h⟩ := all_directions hK hs
  let P (p : Three d) : Fin 3 → V d := ![p.1.1,p.1.2,p.2]
  have hp : Measurable P := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd
  refine ⟨ν.map P,⟨?_⟩,?_⟩
  · rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, measure_univ]
  intro u hu
  have hh : (u 0)^2+(u 1)^2+(u 2)^2 = 1 := by
    have he := EuclideanSpace.real_norm_sq_eq u
    rw [hu,one_pow,Fin.sum_univ_three] at he
    exact he.symm
  let a : Direction := ⟨u 0,u 1,u 2,hh⟩
  have heq : project u ∘ P = proj a := by
    funext p
    rw [Function.comp_apply,project,Fin.sum_univ_three]
    rfl
  rw [Measure.map_map (project_meas u) hp,heq,h a]

def segment : Set ℝ := Icc (-1) 1

def lineLaw : Measure ℝ := (2:ℝ≥0∞)⁻¹ • volume.restrict segment

lemma lineLaw_le : ∀ᵐ x ∂lineLaw, x ≤ 1 := by
  unfold lineLaw
  apply Measure.smul_absolutelyContinuous.ae_le
  filter_upwards [ae_restrict_mem (show MeasurableSet segment from measurableSet_Icc)] with x hx
  exact hx.2

lemma lineLaw_moment : (∫ x : ℝ, x^2 ∂lineLaw) = 1/3 := by
  rw [lineLaw,segment,integral_smul_measure,smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),integral_pow]
  norm_num

/-- Second countability lets us intersect enough full-measure strips. -/
lemma row_ball {μ : Measure (V m)}
    (h : ∀ u : V m, ‖u‖ = 1 → μ.map (fun x => inner ℝ u x) = lineLaw) :
    ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
  let B (u : {u : V m // ‖u‖ = 1}) := {x : V m | 1 < inner ℝ u.val x}
  have hc (u : {u : V m // ‖u‖ = 1}) : Continuous (fun x => inner ℝ u.val x) :=
    continuous_const.inner continuous_id
  have hb (u : {u : V m // ‖u‖ = 1}) : ∀ᵐ x ∂μ, x ∉ B u := by
    have he : ∀ᵐ x ∂μ, inner ℝ u.val x ≤ 1 := by
      apply (ae_map_iff (μ := μ) (p := fun y : ℝ => y ≤ 1)
        (hc u).measurable.aemeasurable measurableSet_Iic).mp
      rw [h u.val u.property]
      exact lineLaw_le
    exact he.mono fun _ hx => not_lt_of_ge hx
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable B
    (fun u => isOpen_lt continuous_const (hc u))
  let _ := hT.to_subtype
  have hu : ∀ᵐ x ∂μ, ∀ i : T, x ∉ B i.val := ae_all_iff.mpr fun i => hb i.val
  filter_upwards [hu] with x hx
  by_contra! hnorm
  have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hnorm
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
  have hinner : inner ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hm : x ∈ ⋃ u, B u := mem_iUnion.mpr ⟨⟨_,hn⟩,hnorm.trans_eq hinner.symm⟩
  rw [← he] at hm
  obtain ⟨u,hu',hx'⟩ := mem_iUnion₂.mp hm
  exact hx ⟨u,hu'⟩ hx'

/-- A random row with uniform projections on the interval has length at most one
and second moment m / 3. -/
theorem row_obstruction (μ : Measure (V m)) [IsProbabilityMeasure μ]
    (h : ∀ u : V m, ‖u‖ = 1 → μ.map (fun x => inner ℝ u x) = lineLaw) :
    m ≤ 3 := by
  have hx (i : Fin m) : μ.map (fun x : V m => x i) = lineLaw := by
    have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    simpa [EuclideanSpace.inner_single_left] using h _ hi
  have hv (i : Fin m) : (∫ x : V m, (x i)^2 ∂μ) = 1/3 := by
    have hm : Measurable (fun x : V m => x i) := by fun_prop
    have hc : Continuous (fun r : ℝ => r^2) := by fun_prop
    rw [← lineLaw_moment, ← hx i, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hs : ∀ᵐ x ∂μ, ∑ i, (x i)^2 ≤ 1 := by
    filter_upwards [row_ball h] with x hu
    rw [← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg x]
  have hi (i : Fin m) : Integrable (fun x : V m => (x i)^2) μ := by
    have hc : Continuous (fun x : V m => (x i)^2) := by fun_prop
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => (x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hx'
  have hm : (∫ x, ∑ i, (x i)^2 ∂μ) ≤ ∫ _x, (1:ℝ) ∂μ :=
    integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (integrable_const _) hs
  rw [integral_finsetSum _ fun i _ => hi i] at hm
  simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_const,probReal_univ,one_smul] at hm
  have h3 : (m : ℝ) ≤ 3 := by linarith
  exact_mod_cast h3

def box (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ => segment

def cube (d : ℕ) : Set (V d) :=
  (fun x : V d => x.ofLp) ⁻¹' box d

lemma cube_body (d : ℕ) : IsConvexBody (cube d) := by
  refine ⟨?_,?_,?_⟩
  · have hc : IsCompact (box d) := by
      have e : box d = {x : Fin d → ℝ | ∀ i, x i ∈ segment} := by
        ext x
        simp [box]
      rw [e]
      exact isCompact_pi_infinite (fun _ : Fin d => (show IsCompact segment from isCompact_Icc))
    have he : cube d = (fun y : Fin d → ℝ => (WithLp.toLp 2 y : V d)) '' box d := by
      ext x
      exact ⟨fun hx => ⟨x.ofLp,hx,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact hy⟩
    rw [he]
    exact hc.image (by fun_prop)
  · intro x hx y hy a b ha hb hab i hi
    change a * x i + b * y i ∈ segment
    exact (convex_Icc (𝕜 := ℝ) (-1) 1) (hx i hi) (hy i hi) ha hb hab
  · let U := ⋂ i : Fin d, {x : V d | x i ∈ Ioo (-1 : ℝ) 1}
    have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (show Continuous (fun x : V d => x i) by fun_prop)
    have hsub : U ⊆ cube d := by
      intro x hx i _
      exact Ioo_subset_Icc_self (mem_iInter.mp hx i)
    have h0 : (0 : V d) ∈ U := by simp [U,mem_Ioo]
    exact ⟨0,interior_maximal hsub hopen h0⟩

lemma cube_symmetric (d : ℕ) (x : V d) : x ∈ cube d ↔ -x ∈ cube d := by
  have hf (y : V d) (h : y ∈ cube d) : -y ∈ cube d := by
    intro i hi
    have he : -1 ≤ y i ∧ y i ≤ 1 := h i hi
    change -1 ≤ -(y i) ∧ -(y i) ≤ 1
    constructor <;> linarith
  exact ⟨hf x, fun h => by simpa using hf (-x) h⟩

lemma cube_marginal (i : Fin d) :
    (uniformOn (cube d)).map (fun x => x i) = lineLaw := by
  let e (x : V d) : Fin d → ℝ := x.ofLp
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hm : MeasurableSet (box d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hv : (volume.restrict (cube d)).map e =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict segment) := by
    change (volume.restrict (e ⁻¹' box d)).map e = _
    rw [← Measure.restrict_map he.measurable hm,he.map_eq]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => segment)
  have hi : Measurable (fun x : V d => x i) := by fun_prop
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞,
      (uniformOn (cube d)).map (fun x => x i) = c • (volume : Measure ℝ).restrict segment := by
    change ∃ c : ℝ≥0∞, (uniformOn (cube d)).map (Function.eval i ∘ e) = _
    rw [uniformOn,Measure.map_smul,← Measure.map_map (measurable_pi_apply i) he.measurable,
      hv, Measure.pi_map_eval,smul_smul]
    exact ⟨_,rfl⟩
  let _ := uniform_prob (cube_body d)
  have hmass : (c • (volume : Measure ℝ).restrict segment) univ = 1 := by
    rw [← hc,Measure.map_apply hi MeasurableSet.univ,preimage_univ,measure_univ]
  have hl : volume segment = 2 := by rw [segment,Real.volume_Icc]; norm_num
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,hl]
    at hmass
  have hv' : c = (2 : ℝ≥0∞)⁻¹ := by
    calc
      c = c * (2 * (2 : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]
      _ = _ := by rw [← mul_assoc,hmass,one_mul]
  rw [hc,hv',lineLaw]

theorem cube_upper {d m : ℕ} (hd : 0 < d) (h : Represents m (cube d)) : m ≤ 3 := by
  obtain ⟨μ,hμ,hm⟩ := h
  let i : Fin d := ⟨0,hd⟩
  let r (p : Fin m → V d) : V m := WithLp.toLp 2 (fun j => p j i)
  have hr : Measurable r := by
    have hc : Continuous r := by unfold r; fun_prop
    exact hc.measurable
  let _ : IsProbabilityMeasure (μ.map r) :=
    ⟨by rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply row_obstruction (μ.map r)
  intro u hu
  have heq : (fun x : V m => inner ℝ u x) ∘ r =
      (fun x : V d => x i) ∘ project (d := d) u := by
    funext p
    simp [r,project,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  have hc : Measurable (fun x : V m => inner ℝ u x) := by fun_prop
  have hi : Measurable (fun x : V d => x i) := by fun_prop
  rw [Measure.map_map hc hr,heq,← Measure.map_map hi (project_meas u),hm u hu,cube_marginal]

/-- Three is the largest possible source dimension, already on the cube. -/
theorem sharp (d : ℕ) (hd : 0 < d) :
    IsConvexBody (cube d) ∧ (∀ x, x ∈ cube d ↔ -x ∈ cube d) ∧
      IsGreatest {m : ℕ | Represents m (cube d)} 3 :=
  ⟨cube_body d,cube_symmetric d,represents_three (cube_body d) (cube_symmetric d),
    fun _ h => cube_upper hd h⟩

/-- Auxiliary algebra for finite zero-sum configurations on the unit sphere. -/
def Balanced (n : ℕ) : Prop :=
  ∃ u : Fin n → Direction, (∑ i, (u i).a) = 0 ∧
    (∑ i, (u i).b) = 0 ∧ (∑ i, (u i).c) = 0

def push {n : ℕ} (a : Direction) (u : Fin n → Direction) : Fin (n+1) → Direction :=
  Fin.cons a u

lemma sum_push {n : ℕ} (f : Direction → ℝ) (a : Direction) (u : Fin n → Direction) :
    (∑ i, f (push a u i)) = f a + ∑ i, f (u i) := by
  rw [Fin.sum_univ_succ]
  simp [push]

lemma Balanced.add_two {n : ℕ} (h : Balanced n) : Balanced (n+2) := by
  obtain ⟨u,ha,hb,hc⟩ := h
  let y : Direction := ⟨-1,0,0,by norm_num⟩
  refine ⟨push axisX (push y u),?_,?_,?_⟩
  · rw [sum_push Direction.a,sum_push Direction.a,ha]
    norm_num [axisX,y]
  · rw [sum_push Direction.b,sum_push Direction.b,hb]
    norm_num [axisX,y]
  · rw [sum_push Direction.c,sum_push Direction.c,hc]
    norm_num [axisX,y]

lemma balanced_three : Balanced 3 := by
  let b := Real.sqrt (3/4)
  have hb : b^2 = 3/4 := Real.sq_sqrt (by norm_num)
  let u : Fin 3 → Direction :=
    ![axisX,⟨-(1/2),b,0,by rw [hb]; norm_num⟩,⟨-(1/2),-b,0,by rw [neg_sq b,hb]; norm_num⟩]
  refine ⟨u,?_,?_,?_⟩ <;> rw [Fin.sum_univ_three]
  · change (1:ℝ) + -(1/2) + -(1/2) = 0
    norm_num
  · change 0 + b + -b = 0
    ring
  · change (0:ℝ) + 0 + 0 = 0
    norm_num

lemma balanced_all (n : ℕ) (hn : 2 ≤ n) : Balanced n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      have hz : Balanced 0 := ⟨fun _ => axisX, by simp⟩
      exact hz.add_two
    by_cases h3 : n = 3
    · subst n
      exact balanced_three
    obtain ⟨k,hk,rfl⟩ : ∃ k, 2 ≤ k ∧ n = k+2 := ⟨n-2,by omega,by omega⟩
    exact (ih k (by omega) hk).add_two

/-- The three-copy theorem extends to every number of copies at least two. -/
theorem all_counts {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : Measure (Fin n → V d), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = uniformOn K) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0 := by
  obtain ⟨u,ha,hb,hc⟩ := balanced_all n hn
  exact finite_directions hK hs u ha hb hc

end FinanceSharp
end

#print axioms FinanceSharp.represents_three
#print axioms FinanceSharp.sharp
#print axioms FinanceSharp.all_counts
