import Mathlib

def wishpool_target_prop : Prop := (
let step : ℝ → ℝ → (ℝ × ℝ) → ℝ → (ℝ × ℝ) :=
  fun w z r a => (a - z * r.2, r.1 - w * r.2)
let evalQuintic : (Fin 5 → ℝ) → ℝ → ℝ :=
  fun a x => ((((x + a 4) * x + a 3) * x + a 2) * x + a 1) * x + a 0
let momentum : (Fin 5 → ℝ) → (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ) :=
  fun a p =>
    let w := p.1
    let z := p.2.1
    let pw := p.2.2.1
    let pz := p.2.2.2
    let rem := [a 4, a 3, a 2, a 1, a 0].foldl (step w z) (1, 0)
    ((2 * pw * pz + w * pz ^ 2) / 2 + rem.2,
      (-(pw ^ 2) - 2 * w * pw * pz + (z - w ^ 2) * pz ^ 2) / 2 - rem.1)
let complexRegion : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 - 4 * p.2.1 < 0}
let criticalOverComplex : (Fin 5 → ℝ) → (ℝ × ℝ × ℝ × ℝ) → Prop :=
  fun a p => p ∈ complexRegion ∧ ¬ Function.Surjective (fderiv ℝ (momentum a) p)
let fiber : (Fin 5 → ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ × ℝ × ℝ) :=
  fun a v => {p | momentum a p = v}
let joinedPlanes : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | x.1 = 0 ∨ x.2 = 0}
(∀ a p, criticalOverComplex a p →
  Nonempty (Homeomorph ↥(fiber a (momentum a p)) ↥joinedPlanes) ∧
  Nonempty (Homeomorph ↥(fiber a (momentum a p) ∩ complexRegion) ↥joinedPlanes)) ∧
(∀ a, (∃ roots : Fin 5 → ℝ, StrictMono roots ∧ ∀ i, evalQuintic a (roots i) = 0) →
  ∀ p, ¬ criticalOverComplex a p)

)
