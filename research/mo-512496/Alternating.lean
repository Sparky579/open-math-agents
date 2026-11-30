import Mathlib

/- The alternating part of the ordered two-token graph Laplacian.
Each pair in edges represents one transposition. Repeated edges are allowed. -/
namespace OrderedTokens
variable {V : Type*} [DecidableEq V]

def alt (f g : V → ℝ) (i j : V) : ℝ := f i * g j - g i * f j

def lap (edges : List (V × V)) (f : V → ℝ) (i : V) : ℝ :=
  (edges.map fun e => f i - f (Equiv.swap e.1 e.2 i)).sum

def pairLap (edges : List (V × V)) (h : V → V → ℝ) (i j : V) : ℝ :=
  (edges.map fun e => h i j - h (Equiv.swap e.1 e.2 i) (Equiv.swap e.1 e.2 j)).sum

private theorem oneSwap (f g : V → ℝ) (a b i j : V) :
    alt f g i j - alt f g (Equiv.swap a b i) (Equiv.swap a b j) =
    (f i - f (Equiv.swap a b i)) * g j -
    (g i - g (Equiv.swap a b i)) * f j +
    f i * (g j - g (Equiv.swap a b j)) -
    g i * (f j - f (Equiv.swap a b j)) := by
  by_cases hab : a = b
  · subst b
    simp
  · by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all [alt, Equiv.swap_apply_def] <;> ring

theorem alternatingLaplacian (edges : List (V × V)) (f g : V → ℝ) (i j : V) :
    pairLap edges (alt f g) i j =
    lap edges f i * g j - lap edges g i * f j +
    f i * lap edges g j - g i * lap edges f j := by
  induction edges with
  | nil => simp [lap, pairLap]
  | cons e tail ih =>
    simp only [pairLap, lap, List.map_cons, List.sum_cons] at ih ⊢
    rw [oneSwap, ih]
    ring

theorem alternatingEigenfunction (edges : List (V × V)) (f g : V → ℝ)
    (r s : ℝ) (hf : ∀ i, lap edges f i = r * f i)
    (hg : ∀ i, lap edges g i = s * g i) (i j : V) :
    pairLap edges (alt f g) i j = (r + s) * alt f g i j := by
  rw [alternatingLaplacian, hf, hg, hg, hf]
  unfold alt
  ring

end OrderedTokens
