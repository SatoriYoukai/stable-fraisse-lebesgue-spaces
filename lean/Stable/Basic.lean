import Mathlib

noncomputable section
namespace Stable

def sign (b : Bool) : ℝ := if b then 1 else -1

def dot {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : ℝ := ∑ j, sign (s j) * x j

abbrev Ball (n : ℕ) := { x : Fin n → ℝ // ∑ j, (x j)^2 ≤ 1 }

end Stable
