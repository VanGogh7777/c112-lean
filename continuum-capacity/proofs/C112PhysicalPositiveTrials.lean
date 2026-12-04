/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import C112PhysicalBandLift
public import C112BandDefiniteJoin

@[expose] public section

/-! Physical full-line and half-line trial spaces from the strict band form. -/

noncomputable section

namespace C112

open MeasureTheory Set
open scoped ComplexInnerProductSpace

theorem correctedBackflow_positive_trials (n : ℕ) :
    ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] FullLine,
      ∀ x, x ≠ 0 → 0 < (⟪correctedBackflow (f x), f x⟫).re := by
  let e := (extendRegion (Ioo (0 : ℝ) 1) measurableSet_Ioo).toContinuousLinearMap
  obtain ⟨f, hf⟩ := bandBackflow_positive_trials (show (0 : ℝ) < 1 by norm_num) n
  refine ⟨e.comp f, fun x hx => ?_⟩
  have he : e.adjoint ∘L correctedBackflow ∘L e = bandBackflow 0 1 :=
    physical_band_compression_eq_bandBackflow (by norm_num)
  have h := congrArg (fun T : BandL2 0 1 →L[ℂ] BandL2 0 1 => T (f x)) he
  change e.adjoint (correctedBackflow (e (f x))) = bandBackflow 0 1 (f x) at h
  simp only [ContinuousLinearMap.comp_apply]
  rw [← e.adjoint_inner_left, h]
  exact hf x hx

theorem ordinaryBackflow_positive_trials (n : ℕ) :
    ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] PositiveMomentumL2,
      ∀ x, x ≠ 0 → 0 < (⟪ordinaryBackflow (f x), f x⟫).re := by
  let e := bandInclusion 0 1
  obtain ⟨f, hf⟩ := bandBackflow_positive_trials (show (0 : ℝ) < 1 by norm_num) n
  refine ⟨e.comp f, fun x hx => ?_⟩
  have he : e.adjoint ∘L ordinaryBackflow ∘L e = bandBackflow 0 1 :=
    ordinary_band_compression_eq_bandBackflow (by norm_num)
  have h := congrArg (fun T : BandL2 0 1 →L[ℂ] BandL2 0 1 => T (f x)) he
  change e.adjoint (ordinaryBackflow (e (f x))) = bandBackflow 0 1 (f x) at h
  simp only [ContinuousLinearMap.comp_apply]
  rw [← e.adjoint_inner_left, h]
  exact hf x hx

end C112

end
