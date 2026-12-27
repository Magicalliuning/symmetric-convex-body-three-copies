import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Duality on a compact triple set for the OMA problem finance-symmetric-body-three-copies.
The final statement is an equivalence. Its right hand side is the remaining inequality.
-/

noncomputable section

open MeasureTheory Set CompactlySupported
open scoped ENNReal

namespace FinanceSym3

/- A pointwise positive test on a vector space of functions can be represented on a
   compact set by a measure. No a priori continuous right inverse is needed. -/
theorem positiveRepresentation {D T : Type} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]
    (A : D →ₗ[ℝ] C_c(T, ℝ)) (I : D →ₗ[ℝ] ℝ)
    (pos : ∀ f, (∀ t, 0 ≤ A f t) → 0 ≤ I f)
    (constants : ∀ r : ℝ, ∃ f, ∀ t, A f t = r) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ ∀ f, (∫ t, A f t ∂μ) = I f := by
  have eqI {u v : D} (e : A u = A v) : I u = I v := by
    apply le_antisymm
    · have h := pos (v - u) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
    · have h := pos (u - v) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
  let B (u : A.range) : D := Classical.choose u.property
  have AB (u : A.range) : A (B u) = (u : C_c(T, ℝ)) := Classical.choose_spec u.property
  let G : A.range →ₗ[ℝ] ℝ := {
    toFun := fun u => I (B u)
    map_add' := fun u v => by
      rw [← map_add]
      apply eqI
      rw [AB, map_add, AB, AB]
      rfl
    map_smul' := fun r u => by
      change I (B (r • u)) = r • I (B u)
      rw [← map_smul]
      apply eqI
      rw [AB, map_smul, AB]
      rfl }
  let F : C_c(T, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range, G⟩
  let s : PointedCone ℝ C_c(T, ℝ) := {
    carrier := {g | 0 ≤ g}
    zero_mem' := by change (0 : C_c(T, ℝ)) ≤ 0; exact le_rfl
    add_mem' := by
      intro g h hg hh
      change 0 ≤ g + h
      exact add_nonneg hg hh
    smul_mem' := by
      rintro ⟨c, hc⟩ g hg
      change 0 ≤ c • g
      change 0 ≤ g at hg
      exact fun t => mul_nonneg hc (hg t) }
  have hs : ∀ x : F.domain, (x : C_c(T, ℝ)) ∈ s → 0 ≤ F x := by
    intro x hx
    change 0 ≤ I (B x)
    apply pos
    intro t
    rw [AB]
    exact (show 0 ≤ (x : C_c(T, ℝ)) from hx) t
  have hd : ∀ y, ∃ x : F.domain, (x : C_c(T, ℝ)) + y ∈ s := by
    intro y
    obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image (map_continuous y).continuousOn
    obtain ⟨u, hu⟩ := constants (-b)
    refine ⟨⟨A u, u, rfl⟩, ?_⟩
    change (0 : C_c(T, ℝ)) ≤ A u + y
    intro t
    change 0 ≤ A u t + y t
    rw [hu]
    have he : b ≤ y t := hb ⟨t, mem_univ _, rfl⟩
    linarith
  obtain ⟨g, hg, hgpos⟩ := riesz_extension s F hs hd
  let L : C_c(T, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g hgpos
  refine ⟨RealRMK.rieszMeasure L, inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  change g (A f) = I f
  let u : A.range := A.rangeRestrict f
  exact (show g (A f) = I (B u) from hg u).trans (eqI (AB u))

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The original marginal and support conditions, independent of a chosen body. -/
def Mixed (ν : Measure (V d)) : Prop :=
  ∃ μ : Measure (Fin 3 → V d), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0

/-- A single real test, on triples that sum exactly to zero. -/
def SingleTest (K : Set (V d)) (ν : Measure (V d)) : Prop :=
  ∀ f : C(V d, ℝ),
    (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → 0 ≤ f a + f b + f c) →
    0 ≤ ∫ x, f x ∂ν

def triples (K : Set (V d)) : Set (Fin 3 → V d) :=
  {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = 0}

lemma compactTriples {K : Set (V d)} (hK : IsCompact K) :
    IsCompact (triples K) := by
  have hc : Continuous (fun x : Fin 3 → V d => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact (isCompact_pi_infinite fun _ : Fin 3 => hK).inter_right
    (isClosed_eq hc continuous_const)

abbrev Tests (d : ℕ) := Fin 3 → C(V d, ℝ)

def evalSum (K : Set (V d)) [CompactSpace (triples K)] :
    Tests d →ₗ[ℝ] C_c(triples K, ℝ) where
  toFun f := {
    toFun := fun t => ∑ i, f i (t.val i)
    continuous_toFun := continuous_finsetSum _ fun i _ =>
      (map_continuous (f i)).comp ((continuous_apply i).comp continuous_subtype_val)
    hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' f g := by
    ext t
    change (∑ i, (f i (t.val i) + g i (t.val i))) =
      (∑ i, f i (t.val i)) + ∑ i, g i (t.val i)
    exact Finset.sum_add_distrib
  map_smul' r f := by
    ext t
    change (∑ i, r • f i (t.val i)) = r • ∑ i, f i (t.val i)
    exact (Finset.smul_sum ..).symm

def intSum (ν : Measure (V d)) (hint : ∀ f : C(V d, ℝ), Integrable f ν) :
    Tests d →ₗ[ℝ] ℝ where
  toFun f := ∑ i, ∫ x, f i x ∂ν
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_add (hint (f i)) (hint (g i))
  map_smul' r f := by
    change (∑ i, ∫ x, r • f i x ∂ν) = r • ∑ i, ∫ x, f i x ∂ν
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _

def oneTest (i : Fin 3) (f : C(V d, ℝ)) : Tests d := fun j => if i = j then f else 0

lemma oneTest_sum (i : Fin 3) (f : C(V d, ℝ)) (x : Fin 3 → V d) :
    (∑ j, oneTest i f j (x j)) = f (x i) := by
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma oneTest_integral {ν : Measure (V d)} (hint : ∀ f : C(V d, ℝ), Integrable f ν)
    (i : Fin 3) (f : C(V d, ℝ)) : intSum ν hint (oneTest i f) = ∫ x, f x ∂ν := by
  change (∑ j, ∫ x, oneTest i f j x ∂ν) = _
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

/-- Only three cyclic permutations are needed to combine the different potentials. -/
lemma family_nonneg {K : Set (V d)} {ν : Measure (V d)}
    (hint : ∀ f : C(V d, ℝ), Integrable f ν) (hs : SingleTest K ν)
    (f : Tests d) (hf : ∀ t : triples K, 0 ≤ ∑ i, f i (t.val i)) :
    0 ≤ intSum ν hint f := by
  let g := f 0 + f 1 + f 2
  have h : 0 ≤ ∫ x, g x ∂ν := by
    apply hs g
    intro a ha b hb c hc hz
    have cyc (a b c : V d) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
        (hz : a + b + c = 0) : 0 ≤ f 0 a + f 1 b + f 2 c := by
      have hmem : ![a,b,c] ∈ triples K := by
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          · exact ha
          · exact hb
          · exact hc
        · rw [Fin.sum_univ_three]
          exact hz
      have ht := hf ⟨![a,b,c], hmem⟩
      rw [Fin.sum_univ_three] at ht
      exact ht
    have h0 := cyc a b c ha hb hc hz
    have h1 := cyc b c a hb hc ha (by rw [← hz]; ac_rfl)
    have h2 := cyc c a b hc ha hb (by rw [← hz]; ac_rfl)
    simp only [g, ContinuousMap.add_apply]
    linarith
  change 0 ≤ ∫ x, (f 0 x + f 1 x) + f 2 x ∂ν at h
  have hi : Integrable (fun x => f 0 x + f 1 x) ν := (hint (f 0)).add (hint (f 1))
  rw [integral_add hi (hint (f 2)), integral_add (hint (f 0)) (hint (f 1))] at h
  change 0 ≤ ∑ i, ∫ x, f i x ∂ν
  rw [Fin.sum_univ_three]
  exact h

theorem mixed_of_singleTest {K : Set (V d)} {ν : Measure (V d)}
    [IsProbabilityMeasure ν] (hK : IsCompact K)
    (hint : ∀ f : C(V d, ℝ), Integrable f ν) (hs : SingleTest K ν) :
    Mixed ν := by
  let _ : CompactSpace (triples K) := isCompact_iff_compactSpace.mp (compactTriples hK)
  have hc : ∀ r : ℝ, ∃ f, ∀ t, evalSum K f t = r := by
    intro r
    refine ⟨oneTest 0 (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum 0 (ContinuousMap.const _ r) t.val
  obtain ⟨ρ, hρ, hrepr⟩ := positiveRepresentation (evalSum K) (intSum ν hint)
    (family_nonneg hint hs) hc
  let p : triples K → (Fin 3 → V d) := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hm (i : Fin 3) : (ρ.map p).map (fun x => x i) = ν := by
    rw [Measure.map_map (measurable_pi_apply i) hp]
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hp).aemeasurable
      (map_continuous f).aestronglyMeasurable]
    have h := hrepr (oneTest i f.toContinuousMap)
    rw [oneTest_integral] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (oneTest_sum i f.toContinuousMap t.val).symm)
  have hprob : IsProbabilityMeasure (ρ.map p) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure (V d) => μ Set.univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply (0 : Fin 3)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h
  refine ⟨ρ.map p, hprob, hm, ?_⟩
  have cont : Continuous (fun x : Fin 3 → V d => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  rw [ae_map_iff hp.aemeasurable (isClosed_eq cont continuous_const).measurableSet]
  exact Filter.Eventually.of_forall fun t => t.property.2

theorem singleTest_of_mixed {K : Set (V d)} {ν : Measure (V d)}
    (hK : IsCompact K) (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    (hint : ∀ f : C(V d, ℝ), Integrable f ν) (hm : Mixed ν) :
    SingleTest K ν := by
  obtain ⟨μ, _, hmap, hz⟩ := hm
  intro f hf
  have hmem (i : Fin 3) : ∀ᵐ x ∂μ, x i ∈ K := by
    apply (ae_map_iff (μ := μ) (p := fun y : V d => y ∈ K)
      (measurable_pi_apply i).aemeasurable hK.isClosed.measurableSet).mp
    rwa [hmap]
  have hi (i : Fin 3) : Integrable (fun x => f (x i)) μ := by
    have h : Integrable f (μ.map (fun x => x i)) := by rw [hmap]; exact hint f
    exact h.comp_measurable (measurable_pi_apply i)
  have hri (i : Fin 3) : (∫ x, f (x i) ∂μ) = ∫ x, f x ∂ν := by
    rw [← hmap i]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (map_continuous f).aestronglyMeasurable).symm
  have h : 0 ≤ ∫ x, f (x 0) + f (x 1) + f (x 2) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hmem 0, hmem 1, hmem 2, hz] with x h0 h1 h2 hx
    rw [Fin.sum_univ_three] at hx
    exact hf _ h0 _ h1 _ h2 hx
  have hj : Integrable (fun x => f (x 0) + f (x 1)) μ := (hi 0).add (hi 1)
  rw [integral_add hj (hi 2), integral_add (hi 0) (hi 1),
    hri, hri, hri] at h
  linarith

/-- These two definitions match the public statement. -/
noncomputable def uniformOn (K : Set (V d)) : Measure (V d) :=
  (volume K)⁻¹ • volume.restrict K

def IsConvexBody (K : Set (V d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma volume_ne_zero {K : Set (V d)} (hK : IsConvexBody K) : volume K ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
    (measure_mono interior_subset))

lemma uniform_prob {K : Set (V d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  refine ⟨?_⟩
  rw [uniformOn, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_ne_zero hK) hK.1.measure_ne_top

lemma uniform_mem {K : Set (V d)} (hK : IsConvexBody K) :
    ∀ᵐ x ∂uniformOn K, x ∈ K :=
  Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hK.1.isClosed.measurableSet)

lemma uniform_integrable {K : Set (V d)} (hK : IsConvexBody K) (f : C(V d, ℝ)) :
    Integrable f (uniformOn K) := by
  have hi : Integrable f (volume.restrict K) :=
    (map_continuous f).continuousOn.integrableOn_compact hK.1
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (volume_ne_zero hK))

theorem uniform_iff_singleTest {K : Set (V d)} (hK : IsConvexBody K) :
    Mixed (uniformOn K) ↔ SingleTest K (uniformOn K) := by
  let _ := uniform_prob hK
  exact ⟨singleTest_of_mixed hK.1 (uniform_mem hK) (uniform_integrable hK),
    mixed_of_singleTest hK.1 (uniform_integrable hK)⟩

def EvenTest (K : Set (V d)) : Prop :=
  ∀ f : C(V d, ℝ), (∀ x, f (-x) = f x) →
    (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K → 0 ≤ f a + f b + f (a + b)) →
    0 ≤ ∫ x, f x ∂uniformOn K

lemma uniform_neg {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) :
    (uniformOn K).map Neg.neg = uniformOn K := by
  have hp : (Neg.neg : V d → V d) ⁻¹' K = K := Set.ext fun x => (hs x).symm
  have hm : Measurable (Neg.neg : V d → V d) := continuous_neg.measurable
  have h := Measure.restrict_map (μ := volume) hm hK.1.isClosed.measurableSet
  have hn : Measure.map (Neg.neg : V d → V d) volume = volume :=
    Measure.map_neg_eq_self (volume : Measure (V d))
  rw [hp, hn] at h
  rw [uniformOn, Measure.map_smul, ← h]

theorem uniform_iff_evenTest {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) :
    Mixed (uniformOn K) ↔ EvenTest K := by
  rw [uniform_iff_singleTest hK]
  constructor
  · intro h f he hf
    apply h f
    intro a ha b hb c hc hz
    have e : a + b = -c := eq_neg_of_add_eq_zero_left hz
    have h1 := hf a ha b hb (e.symm ▸ (hs c).mp hc)
    rwa [e, he] at h1
  · intro h f hf
    let g : C(V d, ℝ) := ⟨fun x => f (-x), (map_continuous f).comp continuous_neg⟩
    have hg : (∫ x, g x ∂uniformOn K) = ∫ x, f x ∂uniformOn K := by
      have hm : Measurable (Neg.neg : V d → V d) := continuous_neg.measurable
      have e := integral_map (μ := uniformOn K) hm.aemeasurable
        (map_continuous f).aestronglyMeasurable
      rw [uniform_neg hK hs] at e
      exact e.symm
    have ht : 0 ≤ ∫ x, (f + g) x ∂uniformOn K := by
      apply h (f + g)
      · intro x
        change f (-x) + f (- -x) = f x + f (-x)
        rw [neg_neg, add_comm]
      · intro a ha b hb hab
        have h0 := hf a ha b hb (-(a + b)) ((hs _).mp hab) (add_neg_cancel _)
        have h1 := hf (-a) ((hs _).mp ha) (-b) ((hs _).mp hb) (a + b) hab
          (by rw [← neg_add, neg_add_cancel])
        change 0 ≤ f a + f (-a) + (f b + f (-b)) + (f (a + b) + f (-(a + b)))
        linarith
    change 0 ≤ ∫ x, f x + g x ∂uniformOn K at ht
    rw [integral_add (uniform_integrable hK f) (uniform_integrable hK g), hg] at ht
    linarith

/-- The full quantifier pattern and the exact probability law in the public problem. -/
theorem original_iff :
    (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 5 ≤ d → IsConvexBody K →
      (∀ x, x ∈ K ↔ -x ∈ K) →
      ∃ μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
        (∀ i, μ.map (fun x => x i) = uniformOn K) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0) ↔
    (∀ (d : ℕ) (K : Set (V d)), 5 ≤ d → IsConvexBody K →
      (∀ x, x ∈ K ↔ -x ∈ K) → EvenTest K) := by
  constructor
  · exact fun h d K hd hk hs => (uniform_iff_evenTest hk hs).mp (h d K hd hk hs)
  · exact fun h d K hd hk hs => (uniform_iff_evenTest hk hs).mpr (h d K hd hk hs)

end FinanceSym3

#print axioms FinanceSym3.original_iff
#print axioms FinanceSym3.uniform_iff_evenTest
