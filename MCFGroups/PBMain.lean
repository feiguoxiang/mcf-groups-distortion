/-
  The main induction for the projection bound: weight-0 representatives, the root analysis,
  paths of one-heavy-child steps, and the length bound for skeletons.
-/
import MCFGroups.PBComb

namespace MCFGroups.PB

variable {N T : Type}

/-! ### Weight-0 representatives -/

open Classical in
/-- A fixed derivable tuple of weight 0 of `B`, when there is one. -/
noncomputable def zt (G : MCFG N T) (Δ : T → Bool) (B : N) : List (List T) :=
  if h : ∃ t, G.Yield B t ∧ wt Δ t = 0 then Classical.choose h else []

/-- Bound for the length of the weight-0 representatives. -/
noncomputable def C0 (G : MCFG N T) (Δ : T → Bool) : Nat :=
  (G.rules.map (fun r => tl (zt G Δ r.lhs))).foldl max 0

theorem sk_eq_of_wt_zero (Δ : T → Bool) {t t' : List (List T)} (h : wt Δ t = 0)
    (h' : wt Δ t' = 0) (hl : t.length = t'.length) : sk Δ t = sk Δ t' := by
  rw [eq_replicate_of_tl_zero (sk Δ t) h, eq_replicate_of_tl_zero (sk Δ t') h', length_sk,
    length_sk, hl]

theorem zero_case (G : MCFG N T) (Δ : T → Bool) {A : N} {t : List (List T)} (h : G.Yield A t)
    (h0 : wt Δ t = 0) : ∃ t', G.Yield A t' ∧ sk Δ t' = sk Δ t ∧ tl t' ≤ C0 G Δ := by
  have hex : ∃ t, G.Yield A t ∧ wt Δ t = 0 := ⟨t, h, h0⟩
  have hz : zt G Δ A = Classical.choose hex := by simp [zt, hex]
  have hspec := Classical.choose_spec hex
  rw [← hz] at hspec
  refine ⟨zt G Δ A, hspec.1, ?_, ?_⟩
  · apply sk_eq_of_wt_zero Δ hspec.2 h0
    rw [hspec.1.length_eq, h.length_eq]
  · obtain ⟨r, hr, hlhs, _⟩ := yield_root h
    have := (foldl_max_le (G.rules.map (fun r => tl (zt G Δ r.lhs))) 0).2 _
      (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [hlhs] at this
    exact this

/-! ### Steps with one heavy child, and roots of the other type -/

/-- `s` is produced by a rule without selected literals, with exactly one child of positive
    weight, whose skeleton is `s'`. -/
def Step (G : MCFG N T) (Δ : T → Bool) (s s' : N × List (List T)) : Prop :=
  ∃ (r : MCFGRule N T) (args : List (List (List T))) (c : Nat) (tc : List (List T)),
    r ∈ G.rules ∧ G.YieldList r.rhs args ∧ r.lhs = s.1 ∧
    sk Δ (MCFG.evalYield args r.yield) = s.2 ∧ tmD Δ r = 0 ∧ npos (wt Δ) args = 1 ∧
    r.rhs[c]? = some s'.1 ∧ args[c]? = some tc ∧ sk Δ tc = s'.2 ∧ wt Δ tc ≠ 0

/-- `s` is produced by a rule that is not of the one-heavy-child kind. -/
def Alpha (G : MCFG N T) (Δ : T → Bool) (s : N × List (List T)) : Prop :=
  ∃ (r : MCFGRule N T) (args : List (List (List T))),
    r ∈ G.rules ∧ G.YieldList r.rhs args ∧ r.lhs = s.1 ∧
    sk Δ (MCFG.evalYield args r.yield) = s.2 ∧ ¬ (tmD Δ r = 0 ∧ npos (wt Δ) args = 1)

inductive GP (G : MCFG N T) (Δ : T → Bool) : List (N × List (List T)) → Prop where
  | last (s : N × List (List T)) : Alpha G Δ s → GP G Δ [s]
  | cons (s t : N × List (List T)) (p : List (N × List (List T))) :
      Step G Δ s t → GP G Δ (t :: p) → GP G Δ (s :: t :: p)

theorem GP.suffix {G : MCFG N T} {Δ : T → Bool} :
    ∀ {l : List (N × List (List T))}, GP G Δ l → ∀ s, s ∈ l →
      ∃ q, GP G Δ (s :: q) ∧ (s :: q).Sublist l
  | _, GP.last s' h, s, hs => by
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨[], GP.last _ h, List.Sublist.refl _⟩
  | _, GP.cons s' t p hst hgp, s, hs => by
    by_cases e : s = s'
    · subst e
      exact ⟨t :: p, GP.cons _ _ _ hst hgp, List.Sublist.refl _⟩
    · have hs' : s ∈ t :: p := by
        simp only [List.mem_cons] at hs
        rcases hs with h | h
        · exact absurd h e
        · exact List.mem_cons.mpr h
      obtain ⟨q, hq, hsub⟩ := GP.suffix hgp s hs'
      exact ⟨q, hq, hsub.cons _⟩

theorem GP.chain {G : MCFG N T} {Δ : T → Bool} :
    ∀ {l : List (N × List (List T))}, GP G Δ l → Ch (Step G Δ) l
  | _, GP.last s _ => Ch.single s
  | _, GP.cons s t p hst hgp => Ch.cons s t p hst (GP.chain hgp)

/-- Properties of a skeleton that is the head of a rule application. -/
def Good (G : MCFG N T) (s : N × List (List T)) : Prop :=
  s.1 ∈ G.rules.map MCFGRule.lhs ∧ s.2.length ≤ maxDim G

theorem good_of_rule (G : MCFG N T) (Δ : T → Bool) {r : MCFGRule N T} (hr : r ∈ G.rules)
    (args : List (List (List T))) (s : N × List (List T)) (h1 : r.lhs = s.1)
    (h2 : sk Δ (MCFG.evalYield args r.yield) = s.2) : Good G s := by
  refine ⟨List.mem_map.mpr ⟨r, hr, h1⟩, ?_⟩
  rw [← h2, length_sk, MCFG.evalYield_length]
  exact dim_le_maxDim G hr

theorem good_of_yield (G : MCFG N T) (Δ : T → Bool) {B : N} {t : List (List T)}
    (h : G.Yield B t) : Good G (B, sk Δ t) := by
  obtain ⟨r, hr, hlhs, hlen⟩ := yield_root h
  refine ⟨List.mem_map.mpr ⟨r, hr, hlhs⟩, ?_⟩
  show (sk Δ t).length ≤ maxDim G
  rw [length_sk, hlen]
  exact dim_le_maxDim G hr

theorem Step.good_left {G : MCFG N T} {Δ : T → Bool} {s s' : N × List (List T)}
    (h : Step G Δ s s') : Good G s := by
  obtain ⟨r, args, _, _, hr, _, h1, h2, _⟩ := h
  exact good_of_rule G Δ hr args s h1 h2

theorem Step.good_right {G : MCFG N T} {Δ : T → Bool} {s s' : N × List (List T)}
    (h : Step G Δ s s') : Good G s' := by
  obtain ⟨r, args, c, tc, hr, hargs, _, _, _, _, hc, htc, hsk, _⟩ := h
  obtain ⟨B, hB, hy⟩ := yieldList_get hargs c tc htc
  rw [hc] at hB
  cases hB
  have := good_of_yield G Δ hy
  rw [hsk] at this
  exact this

theorem GP.good {G : MCFG N T} {Δ : T → Bool} :
    ∀ {l : List (N × List (List T))}, GP G Δ l → ∀ x ∈ l, Good G x
  | _, GP.last s h, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    obtain ⟨r, args, hr, _, h1, h2, _⟩ := h
    exact good_of_rule G Δ hr args x h1 h2
  | _, GP.cons s t p hst hgp, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hst.good_left
    · exact GP.good hgp x (List.mem_cons.mpr hx)

/-! ### Every derivable skeleton starts a duplicate-free path -/

theorem path_exists (G : MCFG N T) (Δ : T → Bool) {A : N} {tup : List (List T)}
    (h : G.Yield A tup) :
    ∃ p, GP G Δ ((A, sk Δ tup) :: p) ∧ ((A, sk Δ tup) :: p).Nodup ∧
      ∀ x ∈ (A, sk Δ tup) :: p, tl x.2 ≤ wt Δ tup := by
  refine yield_induct (G := G) (fun A tup => ∃ p, GP G Δ ((A, sk Δ tup) :: p) ∧
      ((A, sk Δ tup) :: p).Nodup ∧ ∀ x ∈ (A, sk Δ tup) :: p, tl x.2 ≤ wt Δ tup) ?_ h
  intro r args hr hargs ih
  by_cases hb : tmD Δ r = 0 ∧ npos (wt Δ) args = 1
  · obtain ⟨c, tc, hc, hpos, _⟩ := unique_of_npos_one (wt Δ) args hb.2
    obtain ⟨B, hB, hyB⟩ := yieldList_get hargs c tc hc
    obtain ⟨p', hgp, hnd, hwts⟩ := ih c B tc hB hc
    have hge := wt_rule_ge G Δ r (G.rules_wf r hr) args (shaped_of hargs)
    have hle := le_sum_of_mem (wt Δ) (List.mem_of_getElem? hc)
    have hst : Step G Δ (r.lhs, sk Δ (MCFG.evalYield args r.yield)) (B, sk Δ tc) :=
      ⟨r, args, c, tc, hr, hargs, rfl, rfl, hb.1, hb.2, hB, hc, rfl, hpos⟩
    by_cases hs : (r.lhs, sk Δ (MCFG.evalYield args r.yield)) ∈ (B, sk Δ tc) :: p'
    · obtain ⟨q, hq, hsub⟩ := GP.suffix hgp _ hs
      refine ⟨q, hq, hnd.sublist hsub, ?_⟩
      intro x hx
      have := hwts x (hsub.subset hx)
      omega
    · refine ⟨(B, sk Δ tc) :: p', GP.cons _ _ _ hst hgp, List.nodup_cons.mpr ⟨hs, hnd⟩, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_refl _
      · have := hwts x (List.mem_cons.mpr hx)
        omega
  · refine ⟨[], GP.last _ ⟨r, args, hr, hargs, rfl, rfl, hb⟩, by simp, ?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _

/-! ### The skeleton of a one-heavy-child step -/

def pick (i : Nat) (p : Nat × Nat) : Option Nat := if p.1 = i then some p.2 else none

theorem filterMap_flatMap' {α β γ : Type} (f : β → Option γ) (g : α → List β) (l : List α) :
    (l.flatMap g).filterMap f = l.flatMap (fun a => (g a).filterMap f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.filterMap_append, ih]

theorem mem_pick (i j : Nat) (V : List (Nat × Nat)) :
    j ∈ V.filterMap (pick i) ↔ (i, j) ∈ V := by
  simp only [List.mem_filterMap, pick]
  constructor
  · rintro ⟨⟨a, b⟩, hm, h⟩
    by_cases e : a = i
    · simp [e] at h
      subst e; subst h
      exact hm
    · simp [e] at h
  · intro h
    exact ⟨(i, j), h, by simp⟩

theorem nodup_pick (i : Nat) :
    ∀ V : List (Nat × Nat), V.Nodup → (V.filterMap (pick i)).Nodup
  | [], _ => by simp
  | (a, b) :: V, h => by
    rw [List.nodup_cons] at h
    have ih := nodup_pick i V h.2
    by_cases e : a = i
    · subst e
      have : pick a (a, b) = some b := by simp [pick]
      rw [List.filterMap_cons, this, List.nodup_cons]
      exact ⟨fun hm => h.1 ((mem_pick a b V).mp hm), ih⟩
    · have : pick i (a, b) = none := by simp [pick, e]
      rw [List.filterMap_cons, this]
      exact ih

theorem filter_evalComp_single (Δ : T → Bool) (args : List (List (List T))) (c : Nat)
    (t : List (List T)) :
    ∀ comp : List (MCFGAtom T),
      (∀ a, MCFGAtom.tm a ∈ comp → Δ a = false) →
      (∀ i j, i ≠ c → (piece args i j).filter Δ = []) →
      (∀ j, (piece args c j).filter Δ = t.getD j []) →
      (MCFG.evalComp args comp).filter Δ = fl t ((comp.filterMap varOf).filterMap (pick c))
  | [], _, _, _ => by simp [MCFG.evalComp, fl]
  | MCFGAtom.tm a :: rest, h1, h2, h3 => by
    have ha := h1 a List.mem_cons_self
    have ih := filter_evalComp_single Δ args c t rest
      (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 h3
    simp only [MCFG.evalComp, List.filter_cons, ha, varOf, List.filterMap_cons]
    exact ih
  | MCFGAtom.var i j :: rest, h1, h2, h3 => by
    have ih := filter_evalComp_single Δ args c t rest
      (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 h3
    rw [evalComp_var, List.filter_append, ih]
    simp only [varOf, List.filterMap_cons, pick]
    by_cases e : i = c
    · subst e
      simp [fl, h3]
    · simp [e, h2 i j e]

/-- The skeleton produced by a one-heavy-child step merges the components of the skeleton of
    the heavy child. -/
theorem Step.level {G : MCFG N T} {Δ : T → Bool} {s s' : N × List (List T)}
    (h : Step G Δ s s') :
    cntNE s.2 ≤ cntNE s'.2 ∧ (cntNE s.2 = cntNE s'.2 → ∀ e ∈ s'.2, e = [] ∨ e ∈ s.2) := by
  obtain ⟨r, args, c, tc, hr, hargs, _, hsk, htm, hn, hc, htc, hsk', hpos⟩ := h
  obtain ⟨_, hlin, hne⟩ := G.rules_wf r hr
  obtain ⟨c', x, hc', hx, huniq⟩ := unique_of_npos_one (wt Δ) args hn
  have hcc : c' = c := by
    apply Classical.byContradiction
    intro e
    exact hpos (huniq c tc htc (Ne.symm e))
  subst hcc
  have hxt : x = tc := by rw [hc'] at htc; exact Option.some.inj htc
  subst hxt
  let Jf : List (MCFGAtom T) → List Nat := fun comp => (comp.filterMap varOf).filterMap (pick c')
  let Js := r.yield.map Jf
  have hcomp : ∀ comp ∈ r.yield,
      (MCFG.evalComp args comp).filter Δ = fl (sk Δ x) (Jf comp) := by
    intro comp hcm
    apply filter_evalComp_single
    · intro a ha
      apply Classical.byContradiction
      intro hD
      have hD' : Δ a = true := by simpa using hD
      have hm : MCFGAtom.tm a ∈ r.yield.flatten.filter (isTmD Δ) := by
        rw [List.mem_filter]
        exact ⟨List.mem_flatten.mpr ⟨comp, hcm, ha⟩, by simpa [isTmD] using hD'⟩
      unfold tmD at htm
      rw [List.length_eq_zero_iff] at htm
      rw [htm] at hm
      simp at hm
    · intro i j hij
      unfold piece
      cases hi : args[i]? with
      | none => simp [List.getD_eq_getElem?_getD, hi]
      | some y =>
        have hy0 := huniq i y hi hij
        have : args.getD i [] = y := by simp [List.getD_eq_getElem?_getD, hi]
        rw [this]
        have := getD_map' (List.filter Δ) y [] j
        simp only [List.filter_nil] at this
        rw [← this]
        exact getD_nil_of_tl_zero (sk Δ y) hy0 j
    · intro j
      unfold piece
      have : args.getD c' [] = x := by simp [List.getD_eq_getElem?_getD, hc']
      rw [this]
      have := getD_map' (List.filter Δ) x [] j
      simp only [List.filter_nil] at this
      rw [← this]
      rfl
  have hs2 : s.2 = Js.map (fl (sk Δ x)) := by
    rw [← hsk]
    simp only [sk, MCFG.evalYield, List.map_map, Js]
    apply List.map_congr_left
    intro comp hcm
    exact hcomp comp hcm
  have hflat : Js.flatten = r.varOccurrences.filterMap (pick c') := by
    rw [varOccurrences_eq, filterMap_flatMap']
    simp [Js, Jf, List.flatMap_def]
  obtain ⟨B, hB, hyB⟩ := yieldList_get hargs c' x hc'
  have hBs : B = s'.1 := by rw [hc] at hB; exact (Option.some.inj hB).symm
  have hnd : Js.flatten.Nodup := by rw [hflat]; exact nodup_pick c' _ hlin
  have hmem : ∀ j, j ∈ Js.flatten ↔ j < (sk Δ x).length := by
    intro j
    rw [hflat, mem_pick, hne c' j, length_sk, hyB.length_eq]
    constructor
    · rintro ⟨B', hB', hj⟩
      rw [hB] at hB'
      cases hB'
      exact hj
    · intro hj
      exact ⟨B, hB, hj⟩
  have hm := merge_cntNE (sk Δ x) Js hnd hmem
  rw [← hs2, hsk'] at hm
  exact hm

/-! ### Rebuilding along a step -/

theorem set_self_of_getElem? {α : Type} (l : List α) (i : Nat) (a : α) (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

theorem sum_map_add_const {α : Type} (c : Nat) (h : α → Nat) :
    ∀ l : List α, (l.map (fun t => c + h t)).sum = l.length * c + (l.map h).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add_const c h l,
      Nat.succ_mul]
    omega

/-- The cost of one step. -/
noncomputable def Dc (G : MCFG N T) (Δ : T → Bool) : Nat := maxTm G + maxRhs G * C0 G Δ

theorem Step.rebuild {G : MCFG N T} {Δ : T → Bool} {s s' : N × List (List T)}
    (h : Step G Δ s s') {t' : List (List T)} (ht' : G.Yield s'.1 t') (hsk' : sk Δ t' = s'.2) :
    ∃ tup, G.Yield s.1 tup ∧ sk Δ tup = s.2 ∧ tl tup ≤ Dc G Δ + tl t' := by
  obtain ⟨r, args, c, tc, hr, hargs, hlhs, hsk, _, hn, hc, htc, hsktc, hpos⟩ := h
  obtain ⟨c', x, hc', hx, huniq⟩ := unique_of_npos_one (wt Δ) args hn
  have hcc : c' = c := by
    apply Classical.byContradiction
    intro e
    exact hpos (huniq c tc htc (Ne.symm e))
  subst hcc
  have hxt : x = tc := by rw [hc'] at htc; exact Option.some.inj htc
  subst hxt
  have hclt : c' < args.length := (List.getElem?_eq_some_iff.mp hc').1
  let args1 := args.set c' t'
  have hargs1 : G.YieldList r.rhs args1 := yieldList_set hargs c' s'.1 t' hc ht'
  have hskeq : args1.map (sk Δ) = args.map (sk Δ) := by
    simp only [args1, List.map_set]
    rw [hsk', ← hsktc]
    apply set_self_of_getElem?
    simp [hc']
  have hwt' : wt Δ t' = wt Δ x := by simp only [wt, hsk', hsktc]
  let b : List (List T) → Nat := fun t => if wt Δ t = 0 then C0 G Δ else tl t
  obtain ⟨tup, hy, hsk2, hlen⟩ := PB.rebuild Δ b hr hargs1 (by
    intro i B t hB ht
    obtain ⟨B', hB', hyt⟩ := yieldList_get hargs1 i t ht
    rw [hB] at hB'
    cases hB'
    by_cases h0 : wt Δ t = 0
    · obtain ⟨t2, h1, h2, h3⟩ := zero_case G Δ hyt h0
      exact ⟨t2, h1, h2, by simp [b, h0, h3]⟩
    · exact ⟨t, hyt, rfl, by simp [b, h0]⟩)
  refine ⟨tup, hlhs ▸ hy, by rw [hsk2, sk_evalYield_congr Δ hskeq, hsk], ?_⟩
  let hh : List (List T) → Nat := fun t => if wt Δ t = 0 then 0 else tl t
  have hb1 : (args1.map b).sum ≤ args1.length * C0 G Δ + (args1.map hh).sum := by
    rw [← sum_map_add_const]
    apply sum_le_sum_of_le
    intro t _
    simp only [b, hh]
    split <;> omega
  have hb2 : (args1.map hh).sum = hh t' := by
    apply sum_single hh args1 c' t' (by simp [args1, hclt])
    intro i y hi hne
    have : args[i]? = some y := by
      simpa [args1, List.getElem?_set_ne (Ne.symm hne)] using hi
    simp [hh, huniq i y this hne]
  have hb3 : hh t' = tl t' := by simp [hh, hwt', hx]
  have hl1 : args1.length = r.rhs.length := by
    simp [args1, MCFG.YieldList.length_eq hargs]
  have hl2 : args1.length * C0 G Δ ≤ maxRhs G * C0 G Δ :=
    Nat.mul_le_mul_right _ (hl1 ▸ rhs_le_maxRhs G hr)
  unfold Dc
  omega

/-- Walking back along a path. -/
theorem walk (G : MCFG N T) (Δ : T → Bool) (ρ Bα : Nat)
    (hα : ∀ e, Alpha G Δ e → tl e.2 ≤ ρ →
      ∃ tup', G.Yield e.1 tup' ∧ sk Δ tup' = e.2 ∧ tl tup' ≤ Bα) :
    ∀ {l : List (N × List (List T))}, GP G Δ l → (∀ x ∈ l, tl x.2 ≤ ρ) →
      ∀ x q, l = x :: q → ∃ tup', G.Yield x.1 tup' ∧ sk Δ tup' = x.2 ∧
        tl tup' ≤ Bα + q.length * Dc G Δ
  | _, GP.last s h, hw, x, q, he => by
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨tup', h1, h2, h3⟩ := hα _ h (hw _ List.mem_cons_self)
    exact ⟨tup', h1, h2, by simp; omega⟩
  | _, GP.cons s t p hst hgp, hw, x, q, he => by
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨t', h1, h2, h3⟩ := walk G Δ ρ Bα hα hgp
      (fun y hy => hw y (List.mem_cons_of_mem _ hy)) t p rfl
    obtain ⟨tup, g1, g2, g3⟩ := hst.rebuild h1 h2
    refine ⟨tup, g1, g2, ?_⟩
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-! ### Length of duplicate-free paths -/

/-- Lists that may follow `x` on a level of a path. -/
def SameLevel (G : MCFG N T) (x y : N × List (List T)) : Prop :=
  Good G x ∧ Good G y ∧ ∀ e ∈ y.2, e = [] ∨ e ∈ x.2

def enumOf (G : MCFG N T) (x : N × List (List T)) : List (N × List (List T)) :=
  (G.rules.map MCFGRule.lhs).flatMap
    (fun B => (allLists ([] :: x.2) (maxDim G)).map (fun t => (B, t)))

open Classical in
noncomputable def E (G : MCFG N T) (x : N × List (List T)) : List (N × List (List T)) :=
  if Good G x then enumOf G x else [x]

def Mc (G : MCFG N T) : Nat := G.rules.length * (maxDim G + 2) ^ maxDim G + 1

def Mp (G : MCFG N T) : Nat := (maxDim G + 1) * Mc G

theorem mem_enumOf (G : MCFG N T) (x y : N × List (List T)) (hy : Good G y)
    (he : ∀ e ∈ y.2, e ∈ [] :: x.2) : y ∈ enumOf G x := by
  obtain ⟨B, t⟩ := y
  simp only [enumOf, List.mem_flatMap, List.mem_map]
  exact ⟨B, List.mem_map.mp hy.1, t, mem_allLists _ _ _ hy.2 he, rfl⟩

theorem length_enumOf (G : MCFG N T) (x : N × List (List T)) (hx : Good G x) :
    (enumOf G x).length ≤ G.rules.length * (maxDim G + 2) ^ maxDim G := by
  simp only [enumOf, List.length_flatMap, List.length_map]
  rw [sum_map_const]
  have h1 := length_allLists ([] :: x.2) (maxDim G)
  have h2 : ([] :: x.2).length + 1 ≤ maxDim G + 2 := by simp; have := hx.2; omega
  have h3 := Nat.pow_le_pow_left h2 (maxDim G)
  exact Nat.mul_le_mul (Nat.le_of_eq (by simp)) (Nat.le_trans h1 h3)

theorem path_length (G : MCFG N T) (Δ : T → Bool) (p : List (N × List (List T)))
    (hp : GP G Δ p) (hnd : p.Nodup) : p.length ≤ Mp G := by
  apply chain_length_le (Step G Δ) (fun x => cntNE x.2) (SameLevel G) _ _ (E G) (Mc G)
    _ _ _ (maxDim G) p hp.chain hnd
  · intro x hx
    exact Nat.le_trans (cntNE_le_length _) (hp.good x hx).2
  · intro a b hab
    have hl := hab.level
    exact ⟨hl.1, fun e => ⟨hab.good_left, hab.good_right, hl.2 e⟩⟩
  · intro a b c hab hbc
    refine ⟨hab.1, hbc.2.1, ?_⟩
    intro e he
    rcases hbc.2.2 e he with h | h
    · exact Or.inl h
    · exact hab.2.2 e h
  · intro x y hxy
    simp only [E, hxy.1, ite_true]
    apply mem_enumOf G x y hxy.2.1
    intro e he
    rcases hxy.2.2 e he with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  · intro x
    by_cases hx : Good G x
    · simp only [E, hx, ite_true]
      apply mem_enumOf G x x hx
      intro e he
      exact List.mem_cons_of_mem _ he
    · simp [E, hx]
  · intro x
    by_cases hx : Good G x
    · simp only [E, hx, ite_true, Mc]
      have := length_enumOf G x hx
      omega
    · simp [E, hx, Mc]

/-! ### The main induction -/

noncomputable def Kc (G : MCFG N T) (Δ : T → Bool) : Nat := (Mp G + 1) * Dc G Δ

noncomputable def Fb (G : MCFG N T) (Δ : T → Bool) (n : Nat) : Nat :=
  if n = 0 then C0 G Δ else 2 * Kc G Δ * n - Kc G Δ

theorem sum_H (K : Nat) {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map (fun t => if f t = 0 then 0 else 2 * K * f t - K)).sum + K * npos f l =
      2 * K * (l.map f).sum
  | [] => by simp [npos]
  | a :: l => by
    have ih := sum_H K f l
    rw [npos_cons]
    simp only [List.map_cons, List.sum_cons]
    by_cases h : f a = 0
    · simp only [h, pos, ite_true, Nat.zero_add]
      omega
    · simp only [h, pos, ite_false]
      have : K ≤ 2 * K * f a := by
        have := Nat.mul_le_mul_left (2 * K) (Nat.one_le_iff_ne_zero.mpr h)
        omega
      rw [Nat.mul_add, Nat.mul_add]
      omega

theorem alpha_bound (G : MCFG N T) (Δ : T → Bool) (ρ' : Nat)
    (ih : ∀ m, m < ρ' + 1 → ∀ (A : N) (tup : List (List T)), G.Yield A tup → wt Δ tup = m →
      ∃ tup', G.Yield A tup' ∧ sk Δ tup' = sk Δ tup ∧ tl tup' ≤ Fb G Δ m)
    (e : N × List (List T)) (he : Alpha G Δ e) (hw : tl e.2 ≤ ρ' + 1) :
    ∃ tup', G.Yield e.1 tup' ∧ sk Δ tup' = e.2 ∧ tl tup' ≤ Dc G Δ + 2 * Kc G Δ * ρ' := by
  obtain ⟨r, args, hr, hargs, hlhs, hsk, hnb⟩ := he
  have hge := wt_rule_ge G Δ r (G.rules_wf r hr) args (shaped_of hargs)
  have hwe : wt Δ (MCFG.evalYield args r.yield) = tl e.2 := by rw [wt, hsk]
  rw [hwe] at hge
  -- every child is lighter
  have hlt : ∀ t ∈ args, wt Δ t < ρ' + 1 := by
    intro t ht
    by_cases h0 : wt Δ t = 0
    · omega
    · have hle := le_sum_of_mem (wt Δ) ht
      by_cases htm : tmD Δ r = 0
      · have hn : npos (wt Δ) args ≠ 1 := fun h => hnb ⟨htm, h⟩
        have h1 := npos_pos_of_mem (wt Δ) ht h0
        have := lt_sum_of_npos_two (wt Δ) args (by omega) t ht
        omega
      · omega
  obtain ⟨tup, hy, hsk2, hlen⟩ := PB.rebuild Δ (fun t => Fb G Δ (wt Δ t)) hr hargs (by
    intro i B t hB ht
    obtain ⟨B', hB', hyt⟩ := yieldList_get hargs i t ht
    rw [hB] at hB'
    cases hB'
    exact ih _ (hlt t (List.mem_of_getElem? ht)) _ _ hyt rfl)
  refine ⟨tup, hlhs ▸ hy, hsk2.trans hsk, ?_⟩
  let H : List (List T) → Nat := fun t => if wt Δ t = 0 then 0 else 2 * Kc G Δ * wt Δ t - Kc G Δ
  have hb1 : (args.map (fun t => Fb G Δ (wt Δ t))).sum ≤
      args.length * C0 G Δ + (args.map H).sum := by
    rw [← sum_map_add_const]
    apply sum_le_sum_of_le
    intro t _
    simp only [Fb, H]
    split <;> omega
  have hid : (args.map H).sum + Kc G Δ * npos (wt Δ) args =
      2 * Kc G Δ * (args.map (wt Δ)).sum := sum_H (Kc G Δ) (wt Δ) args
  have hl2 : args.length * C0 G Δ ≤ maxRhs G * C0 G Δ :=
    Nat.mul_le_mul_right _ ((MCFG.YieldList.length_eq hargs) ▸ rhs_le_maxRhs G hr)
  have hH : (args.map H).sum ≤ 2 * Kc G Δ * ρ' := by
    by_cases htm : tmD Δ r = 0
    · have hn : npos (wt Δ) args ≠ 1 := fun h => hnb ⟨htm, h⟩
      by_cases h0 : npos (wt Δ) args = 0
      · have := sum_eq_zero_of_npos_zero (wt Δ) args h0
        rw [this, h0] at hid
        simp only [Nat.mul_zero] at hid
        omega
      · have h2 : Kc G Δ * 2 ≤ Kc G Δ * npos (wt Δ) args := Nat.mul_le_mul_left (Kc G Δ) (by omega)
        have h3 : 2 * Kc G Δ * (args.map (wt Δ)).sum ≤ 2 * Kc G Δ * (ρ' + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at h3
        omega
    · have h3 : 2 * Kc G Δ * (args.map (wt Δ)).sum ≤ 2 * Kc G Δ * ρ' :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  unfold Dc
  omega

theorem claim (G : MCFG N T) (Δ : T → Bool) :
    ∀ n ρ, ρ ≤ n → ∀ (A : N) (tup : List (List T)), G.Yield A tup → wt Δ tup = ρ →
      ∃ tup', G.Yield A tup' ∧ sk Δ tup' = sk Δ tup ∧ tl tup' ≤ Fb G Δ ρ := by
  intro n
  induction n with
  | zero =>
    intro ρ hρ A tup hy hw
    have : ρ = 0 := by omega
    subst this
    obtain ⟨t', h1, h2, h3⟩ := zero_case G Δ hy hw
    exact ⟨t', h1, h2, by simpa [Fb] using h3⟩
  | succ n ihn =>
    intro ρ hρ A tup hy hw
    cases ρ with
    | zero =>
      obtain ⟨t', h1, h2, h3⟩ := zero_case G Δ hy hw
      exact ⟨t', h1, h2, by simpa [Fb] using h3⟩
    | succ ρ' =>
      have ih : ∀ m, m < ρ' + 1 → ∀ (A : N) (tup : List (List T)), G.Yield A tup →
          wt Δ tup = m → ∃ tup', G.Yield A tup' ∧ sk Δ tup' = sk Δ tup ∧ tl tup' ≤ Fb G Δ m :=
        fun m hm => ihn m (by omega)
      obtain ⟨p, hgp, hnd, hwts⟩ := path_exists G Δ hy
      have hplen := path_length G Δ _ hgp hnd
      obtain ⟨tup', h1, h2, h3⟩ := walk G Δ (ρ' + 1) (Dc G Δ + 2 * Kc G Δ * ρ')
        (alpha_bound G Δ ρ' ih) hgp (fun x hx => hw ▸ hwts x hx) _ p rfl
      refine ⟨tup', h1, h2, ?_⟩
      have h4 : p.length * Dc G Δ ≤ Mp G * Dc G Δ :=
        Nat.mul_le_mul_right _ (by simp at hplen; omega)
      have h5 : Kc G Δ = Mp G * Dc G Δ + Dc G Δ := by
        simp only [Kc, Nat.succ_mul]
      have h6 : 2 * Kc G Δ * (ρ' + 1) = 2 * Kc G Δ * ρ' + 2 * Kc G Δ := Nat.mul_succ _ _
      simp only [Fb, Nat.succ_ne_zero, ite_false]
      omega

end MCFGroups.PB
