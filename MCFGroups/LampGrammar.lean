/-
  From the combinatorial core to grammars: a multiple context-free grammar for the word
  problem of `C_p ≀ ℤ` would give a factorisation that the core excludes.
-/
import MCFGroups.LampContext

namespace MCFGroups.Lamp

private theorem g_foldl_max_aux (l : List Nat) :
    ∀ b : Nat, b ≤ l.foldl max b ∧ ∀ a, a ∈ l → a ≤ l.foldl max b :=
  foldl_max_le l

private theorem g_le_foldl_max (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.foldl max 0 :=
  (g_foldl_max_aux l 0).2 x hx

/-- A context filled with two tuples, as a factorisation into arcs and context pieces. -/
private theorem bridge (tup hat' : List (List LSym)) : ∀ ctx : List CAtom,
    ∃ (g0 : List LSym) (segs : List Seg),
      weaveU g0 segs = fill tup ctx ∧ weaveR g0 segs = fill hat' ctx ∧
      segs.map (·.u) = (holes ctx).map (fun j => tup.getD j []) ∧
      segs.map (·.r) = (holes ctx).map (fun j => hat'.getD j [])
  | [] => ⟨[], [], by simp [weaveU, fill], by simp [weaveR, fill], by simp [holes],
      by simp [holes]⟩
  | .lit s :: c => by
    obtain ⟨g0, segs, h1, h2, h3, h4⟩ := bridge tup hat' c
    refine ⟨s :: g0, segs, ?_, ?_, ?_, ?_⟩
    · simp only [weaveU, fill] at h1 ⊢; rw [← h1]; rfl
    · simp only [weaveR, fill] at h2 ⊢; rw [← h2]; rfl
    · simpa [holes] using h3
    · simpa [holes] using h4
  | .hole j :: c => by
    obtain ⟨g0, segs, h1, h2, h3, h4⟩ := bridge tup hat' c
    refine ⟨[], ⟨tup.getD j [], hat'.getD j [], g0⟩ :: segs, ?_, ?_, ?_, ?_⟩
    · simp only [weaveU, fill] at h1 ⊢; rw [← h1]; simp
    · simp only [weaveR, fill] at h2 ⊢; rw [← h2]; simp
    · simp [holes, h3]
    · simp [holes, h4]

private theorem sum_perm_getD (f : List LSym → Nat) (tup : List (List LSym)) (ctx : List CAtom)
    (h : (holes ctx).Perm (List.range tup.length)) :
    (((holes ctx).map (fun j => tup.getD j [])).map f).sum = (tup.map f).sum := by
  rw [List.map_map, (h.map _).sum_nat]
  have := range_map_getD f [] tup
  simp only [Function.comp_def]
  rw [this]

theorem not_mcf_of_core (p : Nat) (hcore : Core p) :
    ¬ ∃ (N : Type) (G : MCFG N LSym), ∀ w, G.Lang w ↔ LampWP p w := by
  rintro ⟨N, G, hG⟩
  classical
  let hat : N → List (List LSym) :=
    fun A => if h : ∃ tup, G.Yield A tup then Classical.choose h else []
  have hat_spec : ∀ A tup, G.Yield A tup → G.Yield A (hat A) := by
    intro A tup h
    have hex : ∃ tup, G.Yield A tup := ⟨tup, h⟩
    show G.Yield A (if h : ∃ tup, G.Yield A tup then Classical.choose h else [])
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  let C0 : Nat := (G.rules.map (fun r => ((hat r.lhs).map List.length).sum)).foldl max 0
  have hC0 : ∀ A tup, G.Yield A tup → ((hat A).map List.length).sum ≤ C0 := by
    intro A tup h
    cases h with
    | rule hr _ =>
      exact g_le_foldl_max _ _ (List.mem_map.2 ⟨_, hr, rfl⟩)
  let k : Nat := (G.rules.map (fun r => r.yield.length)).foldl max 0
  have hk : ∀ A tup, G.Yield A tup → G.dim A ≤ k := by
    intro A tup h
    cases h with
    | rule hr _ =>
      rw [← (G.rules_wf _ hr).1]
      exact g_le_foldl_max _ _ (List.mem_map.2 ⟨_, hr, rfl⟩)
  obtain ⟨w, hw, h1, h6, hno⟩ :=
    hcore k (2 * (maxRhs G + 1)) (maxTm G) C0 (by omega)
  have hL : G.Lang w := (hG w).2 hw
  obtain ⟨A, tup, ctx, hY, hperm, hfill, hsub, hlo, hhi⟩ :=
    exists_mid G LSym.t w hL h6 h1
  have hY' : G.Yield A (hat A) := hat_spec A tup hY
  have hWP' : LampWP p (fill (hat A) ctx) := (hG _).1 (hsub _ hY')
  have hlen : tup.length = G.dim A := MCFG.Yield.length_eq hY
  have hlen' : (hat A).length = G.dim A := MCFG.Yield.length_eq hY'
  obtain ⟨g0, segs, e1, e2, e3, e4⟩ := bridge tup (hat A) ctx
  have hp1 : (holes ctx).Perm (List.range tup.length) := by rw [hlen]; exact hperm
  have hp2 : (holes ctx).Perm (List.range (hat A).length) := by rw [hlen']; exact hperm
  have harc : arcT segs = cnt LSym.t tup := by
    unfold arcT cnt
    rw [← sum_perm_getD _ tup ctx hp1, ← e3, List.map_map]
    rfl
  have hrep : repLen segs = ((hat A).map List.length).sum := by
    unfold repLen
    rw [← sum_perm_getD _ (hat A) ctx hp2, ← e4, List.map_map]
    rfl
  have hseg : segs.length ≤ k := by
    have := congrArg List.length e3
    simp only [List.length_map] at this
    rw [this, hperm.length_eq, List.length_range]
    exact hk A tup hY
  apply hno g0 segs hseg (e1.trans hfill) (by rw [harc]; exact hlo) (by rw [harc]; exact hhi)
    (by rw [hrep]; exact hC0 A tup hY)
  rw [e2]; exact hWP'

end MCFGroups.Lamp
