import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-dimensional inequality for the axial construction.
If the density on [0,a] can increase by a factor of at most two between
any pair of points in order, all continuous three-term tests integrate
nonnegatively.  This is the estimate for the residual after removing tails. -/

open MeasureTheory Set
open scoped ENNReal

namespace FinanceInterval

def Admissible (a : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ a → 0 ≤ F u + F v + F (u+v)

def Ratio (a : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ a → w y ≤ 2 * w x

variable {a : ℝ} {F w : ℝ → ℝ}

noncomputable def law (a : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Icc 0 a)).withDensity (fun x => ENNReal.ofReal (w x))

lemma law_eval (a : ℝ) (w : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    law a w s = ∫⁻ x in s ∩ Icc 0 a, ENNReal.ofReal (w x) := by
  rw [law, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma law_finite (h : Ratio a w) : IsFiniteMeasure (law a w) := by
  refine ⟨?_⟩
  rw [law_eval _ _ MeasurableSet.univ, univ_inter]
  refine lt_of_le_of_lt (b := ∫⁻ _x in Icc 0 a, ENNReal.ofReal (2*w 0)) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := a))] with x hx
    exact ENNReal.ofReal_le_ofReal (h 0 x le_rfl hx.1 hx.2)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top

lemma law_mem (a : ℝ) (w : ℝ → ℝ) : ∀ᵐ x ∂law a w, x ∈ Icc 0 a := by
  rw [ae_iff]
  change law a w (Icc 0 a)ᶜ = 0
  rw [law_eval _ _ measurableSet_Icc.compl, compl_inter_self, setLIntegral_empty]

/-- Translate each negative level set by its least element. -/
theorem level (hF : Continuous F) (hf : Admissible a F) (hw : Ratio a w)
    {t : ℝ} (ht : 0 < t) :
    law a w {x | t ≤ 2 * max (-F x) 0} ≤
      2 * law a w {x | t ≤ max (F x) 0} := by
  have hneg : Continuous (fun x => 2 * max (-F x) 0) :=
    continuous_const.mul (hF.neg.max continuous_const)
  have hpos : Continuous (fun x => max (F x) 0) := hF.max continuous_const
  rw [law_eval _ _ (isClosed_le continuous_const hneg).measurableSet,
    law_eval _ _ (isClosed_le continuous_const hpos).measurableSet]
  let A := {x | t ≤ 2 * max (-F x) 0} ∩ Icc (0 : ℝ) a
  let B := {x | t ≤ max (F x) 0} ∩ Icc (0 : ℝ) a
  let W := fun x => ENNReal.ofReal (w x)
  change (∫⁻ x in A, W x) ≤ 2 * ∫⁻ x in B, W x
  have hc : IsCompact A := isCompact_Icc.inter_left (isClosed_le continuous_const hneg)
  rcases A.eq_empty_or_nonempty with he | hn
  · rw [he, setLIntegral_empty]
    exact zero_le
  obtain ⟨p, hp⟩ := hc.exists_isLeast hn
  have hlow (x : ℝ) (hx : x ∈ A) : t ≤ 2 * (-F x) := by
    have h1 : t ≤ 2 * max (-F x) 0 := hx.1
    rcases le_total 0 (-F x) with h | h
    · rwa [max_eq_left h] at h1
    · rw [max_eq_right h] at h1
      linarith
  have pp : 0 ≤ p := hp.1.2.1
  have hsub : (fun x => x - p) '' A ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : p ≤ x := hp.2 hx
    have h2 : x ≤ a := hx.2.2
    change t ≤ max (F (x-p)) 0 ∧ 0 ≤ x-p ∧ x-p ≤ a
    refine ⟨le_trans ?_ (le_max_left _ _), sub_nonneg.mpr h1, by linarith⟩
    have he := hf p (x-p) pp (sub_nonneg.mpr h1) (by linarith)
    rw [add_sub_cancel] at he
    linarith [hlow p hp.1, hlow x hx]
  calc
    (∫⁻ x in A, W x) ≤ ∫⁻ x in A, 2 * W (x-p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
      have hle := hw (x-p) x (sub_nonneg.mpr (hp.2 hx)) (by linarith) hx.2.2
      have he := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at he
      exact he
    _ = 2 * ∫⁻ x in (fun x => x - p) '' A, W x := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      exact congrArg (fun q : ℝ≥0∞ => 2 * q)
        ((measurePreserving_sub_right volume p).setLIntegral_comp_emb
          (MeasurableEquiv.subRight p).measurableEmbedding W A)
    _ ≤ 2 * ∫⁻ x in B, W x := mul_le_mul_right (lintegral_mono_set hsub) 2

/-- The factor two is sharp. The statement uses ordinary Lebesgue integration. -/
theorem weighted (hF : Continuous F) (hf : Admissible a F)
    (hm : Measurable w) (hn : ∀ x ∈ Icc 0 a, 0 ≤ w x) (hw : Ratio a w) :
    0 ≤ ∫ x in Icc 0 a, w x * F x := by
  let μ := law a w
  let _ : IsFiniteMeasure μ := law_finite hw
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
    have h : Integrable g (μ.restrict (Icc 0 a)) :=
      hg.continuousOn.integrableOn_compact isCompact_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem (law_mem a w)] at h
  let P (x : ℝ) := max (F x) 0
  let N (x : ℝ) := max (-F x) 0
  have hp : Continuous P := hF.max continuous_const
  have hd : Continuous N := hF.neg.max continuous_const
  have hd2 : Continuous (fun x => 2 * N x) := continuous_const.mul hd
  have hP : 0 ≤ᵐ[μ] P := Filter.Eventually.of_forall fun _ => le_max_right _ _
  have hN : 0 ≤ᵐ[μ] (fun x => 2 * N x) :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (by norm_num) (le_max_right _ _)
  have hbound : (∫ x, 2 * N x ∂μ) ≤ 2 * ∫ x, P x ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (integral_nonneg_of_ae hP)),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal (hi hd2) hN,
      ofReal_integral_eq_lintegral_ofReal (hi hp) hP,
      lintegral_eq_lintegral_meas_le μ hN hd2.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_le μ hP hp.measurable.aemeasurable,
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact level hF hf hw ht
  rw [integral_const_mul] at hbound
  have hfinal : 0 ≤ ∫ x, F x ∂μ := by
    have he : F = fun x => P x - N x := by
      funext x
      dsimp [P,N]
      rcases le_total 0 (F x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [he, integral_sub (hi hp) (hi hd)]
    linarith
  have he : (∫ x, F x ∂μ) = ∫ x in Icc 0 a, w x * F x := by
    dsimp only [μ, law]
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := a))] with x hx
    rw [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul]
  rwa [← he]

end FinanceInterval

#print axioms FinanceInterval.weighted
