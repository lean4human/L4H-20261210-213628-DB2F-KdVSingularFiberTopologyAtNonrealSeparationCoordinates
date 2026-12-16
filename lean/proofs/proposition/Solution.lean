import Target
import KdVSingularFiber

open KdVFiber

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  constructor
  · intro a p₀ h
    obtain ⟨hΔ,hcrit⟩ := h
    change ¬ Function.Surjective (fderiv ℝ (physicalMomentum a) p₀) at hcrit
    obtain ⟨d,u,b,hb,hfactor⟩ := critical_factor a p₀ hΔ hcrit
    let v := physicalMomentum a p₀
    have hAxes : axes = {x : Pair × Pair | x.1=0 ∨ x.2=0} := by
      ext x
      change (x.2=0 ∨ x.1=0) ↔ (x.1=0 ∨ x.2=0)
      exact or_comm
    have h₀ : targetSet false a v = {p | physicalMomentum a p=v} := by ext; simp [targetSet]
    have h₁ : targetSet true a v =
        {p | physicalMomentum a p=v} ∩ {p : KdV.Tuple | p.1^2-4*p.2.1<0} := by
      ext
      simp [targetSet]
    refine ⟨⟨(Homeomorph.setCongr h₀.symm).trans
      ((fiber_homeomorph false a v d u b hb hfactor).trans (Homeomorph.setCongr hAxes))⟩,
      ⟨(Homeomorph.setCongr h₁.symm).trans
      ((fiber_homeomorph true a v d u b hb hfactor).trans (Homeomorph.setCongr hAxes))⟩⟩
  · rintro a ⟨f,hm,hroot⟩ p ⟨hΔ,hcrit⟩
    apply hcrit
    apply regular_case a _ p hΔ
    refine ⟨f,hm,?_⟩
    intro i
    simpa [quintic] using hroot i
