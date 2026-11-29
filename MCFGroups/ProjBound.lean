/-
  A linear bound for projections of multiple context-free languages.

  Let `G` be a (non-erasing) multiple context-free grammar over the terminal alphabet `T`
  and let `Δ : T → Bool` select a set of letters.  Then there is a constant `C` such that
  every word `w` of the language has a companion `w'` in the language with the same
  `Δ`-letters in the same order (`w'.filter Δ = w.filter Δ`) and with length at most
  `C * (number of Δ-letters + 1)`.
-/
import MCFGroups.PBMain

namespace MCFGroups

variable {N T : Type}

/-- **Projection bound.** -/
theorem projection_bound (G : MCFG N T) (Δ : T → Bool) :
    ∃ C : Nat, ∀ w : List T, G.Lang w →
      ∃ w' : List T, G.Lang w' ∧ w'.filter Δ = w.filter Δ ∧
        w'.length ≤ C * ((w.filter Δ).length + 1) := by
  refine ⟨PB.C0 G Δ + 2 * PB.Kc G Δ, ?_⟩
  intro w hw
  have hy : G.Yield G.start [w] := hw
  obtain ⟨tup', h1, h2, h3⟩ := PB.claim G Δ _ _ (Nat.le_refl _) _ _ hy rfl
  have hlen : tup'.length = 1 := by rw [h1.length_eq, G.dim_start]
  match tup', hlen, h1, h2, h3 with
  | [w'], _, h1, h2, h3 =>
    refine ⟨w', h1, by simpa [PB.sk] using h2, ?_⟩
    have hwt : PB.wt Δ [w] = (w.filter Δ).length := by simp [PB.wt, PB.tl, PB.sk]
    have htl : PB.tl [w'] = w'.length := by simp [PB.tl]
    rw [htl, hwt] at h3
    unfold PB.Fb at h3
    generalize (w.filter Δ).length = n at h3 ⊢
    split at h3
    · subst n
      simp only [Nat.zero_add, Nat.mul_one]
      omega
    · have : 2 * PB.Kc G Δ * n ≤ (PB.C0 G Δ + 2 * PB.Kc G Δ) * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega

end MCFGroups
