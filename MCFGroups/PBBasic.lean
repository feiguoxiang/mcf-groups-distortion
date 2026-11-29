/-
  Basic facts for the projection bound: skeletons, evaluation of rules, lengths and
  weights, induction on derivations, and replacing the arguments of a rule.
-/
import MCFGroups.MCFG

namespace MCFGroups.PB

variable {N T : Type}

/-! ### General list lemmas -/

theorem range_map_getD {α β : Type} (f : α → β) (d : α) (l : List α) :
    (List.range l.length).map (fun j => f (l.getD j d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

theorem foldl_max_le (l : List Nat) :
    ∀ b : Nat, b ≤ l.foldl max b ∧ ∀ a, a ∈ l → a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    have h := ih (max b c)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.foldl_cons]
    rcases ha with rfl | ha
    · omega
    · exact h.2 a ha

theorem sum_map_flatMap {α β : Type} (f : β → Nat) (g : α → List β) (l : List α) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A sum over a duplicate-free list is bounded by the sum over any list that contains
    its non-zero terms. -/
theorem sum_nodup_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (V U : List α), V.Nodup → (∀ p, p ∈ V → f p ≠ 0 → p ∈ U) →
      (V.map f).sum ≤ (U.map f).sum
  | [], _, _, _ => by simp
  | p :: V, U, hV, hU => by
    rw [List.nodup_cons] at hV
    by_cases h0 : f p = 0
    · have := sum_nodup_le f V U hV.2 (fun q hq hq0 => hU q (List.mem_cons_of_mem _ hq) hq0)
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hp : p ∈ U := hU p List.mem_cons_self h0
      have hperm := List.perm_cons_erase hp
      have hs := (hperm.map f).sum_nat
      have := sum_nodup_le f V (U.erase p) hV.2 (fun q hq hq0 => by
        have hne : q ≠ p := fun e => hV.1 (e ▸ hq)
        exact (List.mem_erase_of_ne hne).mpr (hU q (List.mem_cons_of_mem _ hq) hq0))
      simp only [List.map_cons, List.sum_cons] at hs ⊢
      omega

theorem le_sum_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem sum_le_sum_of_le {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (d : α) (i : Nat) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-! ### Skeletons -/

/-- Total length of a tuple. -/
def tl (t : List (List T)) : Nat := (t.map List.length).sum

/-- The skeleton of a tuple: every component projected to the selected letters. -/
def sk (Δ : T → Bool) (t : List (List T)) : List (List T) := t.map (List.filter Δ)

/-- The weight of a tuple: the number of selected letters in it. -/
def wt (Δ : T → Bool) (t : List (List T)) : Nat := tl (sk Δ t)

theorem wt_eq (Δ : T → Bool) (t : List (List T)) :
    wt Δ t = (t.map (fun u => (u.filter Δ).length)).sum := by
  simp [wt, tl, sk, List.map_map, Function.comp_def]

theorem length_sk (Δ : T → Bool) (t : List (List T)) : (sk Δ t).length = t.length := by
  simp [sk]

theorem tl_cons (u : List T) (t : List (List T)) : tl (u :: t) = u.length + tl t := by
  simp [tl]

theorem tl_nil : tl ([] : List (List T)) = 0 := by simp [tl]

/-- A tuple whose total length is zero consists of empty components. -/
theorem eq_replicate_of_tl_zero : ∀ (t : List (List T)), tl t = 0 →
    t = List.replicate t.length []
  | [], _ => rfl
  | u :: t, h => by
    rw [tl_cons] at h
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht := eq_replicate_of_tl_zero t (by omega)
    simp only [List.length_cons, List.replicate_succ, hu]
    exact congrArg _ ht

theorem getD_nil_of_tl_zero (t : List (List T)) (h : tl t = 0) (j : Nat) : t.getD j [] = [] := by
  rw [eq_replicate_of_tl_zero t h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-! ### Evaluation -/

/-- Component `j` of argument `i`, empty if out of range. -/
def piece (args : List (List (List T))) (i j : Nat) : List T := (args.getD i []).getD j []

theorem evalComp_var (args : List (List (List T))) (i j : Nat) (rest : List (MCFGAtom T)) :
    MCFG.evalComp args (MCFGAtom.var i j :: rest) = piece args i j ++ MCFG.evalComp args rest := by
  simp only [MCFG.evalComp, piece, List.getD_eq_getElem?_getD]
  cases h : args[i]? with
  | none => simp
  | some tup =>
    cases h' : tup[j]? <;> simp [h']

def isTm : MCFGAtom T → Bool
  | .tm _ => true
  | .var _ _ => false

/-- Literal terminals that are selected. -/
def isTmD (Δ : T → Bool) : MCFGAtom T → Bool
  | .tm a => Δ a
  | .var _ _ => false

def varOf : MCFGAtom T → Option (Nat × Nat)
  | .tm _ => none
  | .var i j => some (i, j)

/-- Number of literal terminals in the yield of a rule. -/
def tmCount (r : MCFGRule N T) : Nat := (r.yield.flatten.filter isTm).length

/-- Number of selected literal terminals in the yield of a rule. -/
def tmD (Δ : T → Bool) (r : MCFGRule N T) : Nat := (r.yield.flatten.filter (isTmD Δ)).length

def maxRhs (G : MCFG N T) : Nat := (G.rules.map (fun r => r.rhs.length)).foldl max 0
def maxTm (G : MCFG N T) : Nat := (G.rules.map tmCount).foldl max 0
def maxDim (G : MCFG N T) : Nat := (G.rules.map (fun r => r.yield.length)).foldl max 0

theorem rhs_le_maxRhs (G : MCFG N T) {r : MCFGRule N T} (hr : r ∈ G.rules) :
    r.rhs.length ≤ maxRhs G :=
  (foldl_max_le _ 0).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem tmCount_le_maxTm (G : MCFG N T) {r : MCFGRule N T} (hr : r ∈ G.rules) :
    tmCount r ≤ maxTm G :=
  (foldl_max_le _ 0).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem dim_le_maxDim (G : MCFG N T) {r : MCFGRule N T} (hr : r ∈ G.rules) :
    r.yield.length ≤ maxDim G :=
  (foldl_max_le _ 0).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem varOccurrences_eq (r : MCFGRule N T) :
    r.varOccurrences = r.yield.flatMap (fun comp => comp.filterMap varOf) := by
  unfold MCFGRule.varOccurrences
  congr 1

/-- Exact letter count of an evaluated component, for any additive measure given by a filter. -/
theorem length_filter_evalComp (Δ : T → Bool) (args : List (List (List T)))
    (comp : List (MCFGAtom T)) :
    ((MCFG.evalComp args comp).filter Δ).length =
      (comp.filter (isTmD Δ)).length +
        ((comp.filterMap varOf).map (fun p => ((piece args p.1 p.2).filter Δ).length)).sum := by
  induction comp with
  | nil => simp [MCFG.evalComp]
  | cons a c ih =>
    cases a with
    | tm s =>
      simp only [MCFG.evalComp, List.filter_cons, isTmD, varOf, List.filterMap_cons]
      split <;> simp_all <;> omega
    | var i j =>
      rw [evalComp_var]
      simp only [List.filter_append, List.length_append, isTmD, List.filter_cons, varOf,
        List.filterMap_cons, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem length_evalComp (args : List (List (List T))) (comp : List (MCFGAtom T)) :
    (MCFG.evalComp args comp).length =
      (comp.filter isTm).length +
        ((comp.filterMap varOf).map (fun p => (piece args p.1 p.2).length)).sum := by
  induction comp with
  | nil => simp [MCFG.evalComp]
  | cons a c ih =>
    cases a with
    | tm s =>
      simp only [MCFG.evalComp, List.filter_cons, isTm, varOf, List.filterMap_cons,
        List.length_cons, ite_true]
      omega
    | var i j =>
      rw [evalComp_var]
      simp only [List.length_append, isTm, List.filter_cons, varOf,
        List.filterMap_cons, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem tl_evalYield (args : List (List (List T))) (yield : List (List (MCFGAtom T))) :
    tl (MCFG.evalYield args yield) =
      (yield.flatten.filter isTm).length +
        ((yield.flatMap (fun comp => comp.filterMap varOf)).map
          (fun p => (piece args p.1 p.2).length)).sum := by
  induction yield with
  | nil => simp [tl, MCFG.evalYield]
  | cons c y ih =>
    have hc := length_evalComp args c
    simp only [tl, MCFG.evalYield, List.map_cons, List.sum_cons, List.flatten_cons,
      List.filter_append, List.length_append, List.flatMap_cons, List.map_append,
      List.sum_append_nat] at ih ⊢
    omega

theorem wt_evalYield (Δ : T → Bool) (args : List (List (List T)))
    (yield : List (List (MCFGAtom T))) :
    wt Δ (MCFG.evalYield args yield) =
      (yield.flatten.filter (isTmD Δ)).length +
        ((yield.flatMap (fun comp => comp.filterMap varOf)).map
          (fun p => ((piece args p.1 p.2).filter Δ).length)).sum := by
  rw [wt_eq]
  induction yield with
  | nil => simp [MCFG.evalYield]
  | cons c y ih =>
    have hc := length_filter_evalComp Δ args c
    simp only [MCFG.evalYield, List.map_cons, List.sum_cons, List.flatten_cons,
      List.filter_append, List.length_append, List.flatMap_cons, List.map_append,
      List.sum_append_nat] at ih ⊢
    omega

/-! ### All coordinates of a list of tuples -/

def allPairs (args : List (List (List T))) : List (Nat × Nat) :=
  (List.range args.length).flatMap
    (fun i => (List.range (args.getD i []).length).map (fun j => (i, j)))

theorem sum_allPairs (h : List T → Nat) (args : List (List (List T))) :
    ((allPairs args).map (fun p => h (piece args p.1 p.2))).sum =
      (args.map (fun t => (t.map h).sum)).sum := by
  unfold allPairs
  rw [sum_map_flatMap]
  have : (fun i => (((List.range (args.getD i []).length).map (fun j => (i, j))).map
      (fun p : Nat × Nat => h (piece args p.1 p.2))).sum) =
      (fun i => ((args.getD i []).map h).sum) := by
    funext i
    rw [List.map_map]
    exact congrArg List.sum (range_map_getD h [] (args.getD i []))
  rw [this]
  exact congrArg List.sum (range_map_getD (fun t => (t.map h).sum) [] args)

theorem mem_allPairs_iff (args : List (List (List T))) (i j : Nat) :
    (i, j) ∈ allPairs args ↔ i < args.length ∧ j < (args.getD i []).length := by
  simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i', hi', j', hj', he⟩
    cases he
    exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, hj, rfl⟩

theorem mem_allPairs_of_ne (h : List T → Nat) (h0 : h [] = 0) (args : List (List (List T)))
    (p : Nat × Nat) (hp : h (piece args p.1 p.2) ≠ 0) : p ∈ allPairs args := by
  obtain ⟨i, j⟩ := p
  rw [mem_allPairs_iff]
  have hi : i < args.length := by
    apply Classical.byContradiction
    intro hn
    apply hp
    simp [piece, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn), h0]
  refine ⟨hi, ?_⟩
  apply Classical.byContradiction
  intro hn
  apply hp
  simp only [piece]
  generalize args.getD i [] = t at hn
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn), h0]

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hinj, hnd => by
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at *
    refine ⟨?_, nodup_map_on f l (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) hnd.2⟩
    rintro ⟨x, hx, he⟩
    exact hnd.1 (hinj x (by simp [hx]) a (by simp) he ▸ hx)

theorem nodup_flatMap_pairs (m : Nat → Nat) :
    ∀ l : List Nat, l.Nodup →
      (l.flatMap (fun i => (List.range (m i)).map (fun j => (i, j)))).Nodup
  | [], _ => by simp
  | i :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, nodup_flatMap_pairs m l hl.2, ?_⟩
    · apply nodup_map_on _ _ _ List.nodup_range
      intro a _ b _ hab
      simpa using hab
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, List.mem_range] at ha
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb
      obtain ⟨j, _, rfl⟩ := ha
      obtain ⟨i', hi', j', _, he⟩ := hb
      cases he
      exact hl.1 hi'

theorem nodup_allPairs (args : List (List (List T))) : (allPairs args).Nodup :=
  nodup_flatMap_pairs (fun i => (args.getD i []).length) _ List.nodup_range

/-! ### Length and weight of an evaluated rule -/

theorem tl_rule_le (r : MCFGRule N T) (hlin : r.isLinear) (args : List (List (List T))) :
    tl (MCFG.evalYield args r.yield) ≤ tmCount r + (args.map tl).sum := by
  rw [tl_evalYield, ← varOccurrences_eq]
  have h2 := sum_nodup_le (fun p : Nat × Nat => (piece args p.1 p.2).length)
    r.varOccurrences (allPairs args) hlin
    (fun p _ hp => mem_allPairs_of_ne List.length rfl args p hp)
  rw [sum_allPairs List.length] at h2
  unfold tmCount
  have : (args.map (fun t => (t.map List.length).sum)) = args.map tl := rfl
  rw [this] at h2
  omega

/-- Shape of the arguments of a derivation step. -/
def Shaped (G : MCFG N T) (Bs : List N) (args : List (List (List T))) : Prop :=
  args.length = Bs.length ∧ ∀ (i : Nat) (t : List (List T)), args[i]? = some t → ∃ B, Bs[i]? = some B ∧ t.length = G.dim B

theorem wt_rule_ge (G : MCFG N T) (Δ : T → Bool) (r : MCFGRule N T) (hwf : r.WellFormed G.dim)
    (args : List (List (List T))) (hsh : Shaped G r.rhs args) :
    tmD Δ r + (args.map (wt Δ)).sum ≤ wt Δ (MCFG.evalYield args r.yield) := by
  rw [wt_evalYield, ← varOccurrences_eq]
  have h2 := sum_nodup_le (fun p : Nat × Nat => ((piece args p.1 p.2).filter Δ).length)
    (allPairs args) r.varOccurrences (nodup_allPairs args) (by
      intro p hp _
      obtain ⟨i, j⟩ := p
      rw [mem_allPairs_iff] at hp
      obtain ⟨hi, hj⟩ := hp
      have hget : args[i]? = some (args[i]'hi) := List.getElem?_eq_getElem hi
      obtain ⟨B, hB, hlen⟩ := hsh.2 i _ hget
      rw [hwf.2.2 i j]
      refine ⟨B, hB, ?_⟩
      rw [← hlen]
      simpa [List.getD_eq_getElem?_getD, hget] using hj)
  rw [sum_allPairs (fun u => (u.filter Δ).length)] at h2
  have : (args.map (fun t => (t.map (fun u => (u.filter Δ).length)).sum)) = args.map (wt Δ) := by
    congr 1; funext t; rw [wt_eq]
  rw [this] at h2
  unfold tmD
  omega

theorem wt_rule_le (Δ : T → Bool) (r : MCFGRule N T) (hlin : r.isLinear)
    (args : List (List (List T))) :
    wt Δ (MCFG.evalYield args r.yield) ≤ tmD Δ r + (args.map (wt Δ)).sum := by
  rw [wt_evalYield, ← varOccurrences_eq]
  have h2 := sum_nodup_le (fun p : Nat × Nat => ((piece args p.1 p.2).filter Δ).length)
    r.varOccurrences (allPairs args) hlin
    (fun p _ hp => mem_allPairs_of_ne (fun u => (u.filter Δ).length) rfl args p hp)
  rw [sum_allPairs (fun u => (u.filter Δ).length)] at h2
  have : (args.map (fun t => (t.map (fun u => (u.filter Δ).length)).sum)) = args.map (wt Δ) := by
    congr 1; funext t; rw [wt_eq]
  rw [this] at h2
  unfold tmD
  omega

/-! ### Functoriality -/

theorem piece_map_sk (Δ : T → Bool) (args : List (List (List T))) (i j : Nat) :
    piece (args.map (sk Δ)) i j = (piece args i j).filter Δ := by
  unfold piece
  have h1 : (args.map (sk Δ)).getD i [] = sk Δ (args.getD i []) := by
    have := getD_map' (sk Δ) args [] i
    simpa [sk] using this
  rw [h1]
  have := getD_map' (List.filter Δ) (args.getD i []) [] j
  simpa [sk] using this

theorem filter_evalComp_sk (Δ : T → Bool) (args : List (List (List T)))
    (comp : List (MCFGAtom T)) :
    (MCFG.evalComp args comp).filter Δ = (MCFG.evalComp (args.map (sk Δ)) comp).filter Δ := by
  induction comp with
  | nil => simp [MCFG.evalComp]
  | cons a c ih =>
    cases a with
    | tm s =>
      simp only [MCFG.evalComp, List.filter_cons, ih]
    | var i j =>
      rw [evalComp_var, evalComp_var, List.filter_append, List.filter_append, ih,
        piece_map_sk, List.filter_filter]
      simp

theorem sk_evalYield_map (Δ : T → Bool) (args : List (List (List T)))
    (yield : List (List (MCFGAtom T))) :
    sk Δ (MCFG.evalYield args yield) = sk Δ (MCFG.evalYield (args.map (sk Δ)) yield) := by
  simp only [sk, MCFG.evalYield, List.map_map]
  apply List.map_congr_left
  intro comp _
  exact filter_evalComp_sk Δ args comp

/-- The skeleton of an evaluated rule depends only on the skeletons of the arguments. -/
theorem sk_evalYield_congr (Δ : T → Bool) {args args' : List (List (List T))}
    (h : args.map (sk Δ) = args'.map (sk Δ)) (yield : List (List (MCFGAtom T))) :
    sk Δ (MCFG.evalYield args yield) = sk Δ (MCFG.evalYield args' yield) := by
  rw [sk_evalYield_map, h, ← sk_evalYield_map]

/-! ### Derivations -/

mutual
  theorem yield_induct {G : MCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {A : N} {tup : List (List T)} : G.Yield A tup → P A tup
    | MCFG.Yield.rule (r := r) (args := args) hr hargs =>
      step r args hr hargs (yieldList_induct P step hargs)

  theorem yieldList_induct {G : MCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {Bs : List N} {args : List (List (List T))} : G.YieldList Bs args →
        ∀ (i : Nat) (B : N) (t : List (List T)), Bs[i]? = some B → args[i]? = some t → P B t
    | MCFG.YieldList.nil, _, _, _, h, _ => by simp at h
    | MCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
      simp at h ht; subst h; subst ht
      exact yield_induct P step hy
    | MCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
      yieldList_induct P step hrest i B t (by simpa using h) (by simpa using ht)
end

theorem yieldList_get {G : MCFG N T} {Bs : List N} {args : List (List (List T))} :
    G.YieldList Bs args → ∀ (i : Nat) (t : List (List T)), args[i]? = some t →
      ∃ B, Bs[i]? = some B ∧ G.Yield B t
  | MCFG.YieldList.nil, _, _, h => by simp at h
  | MCFG.YieldList.cons hy hrest, 0, t, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hy⟩
  | MCFG.YieldList.cons hy hrest, i + 1, t, h => by
    simpa using yieldList_get hrest i t (by simpa using h)

theorem shaped_of {G : MCFG N T} {Bs : List N} {args : List (List (List T))}
    (h : G.YieldList Bs args) : Shaped G Bs args := by
  refine ⟨MCFG.YieldList.length_eq h, ?_⟩
  intro i t ht
  obtain ⟨B, hB, hy⟩ := yieldList_get h i t ht
  exact ⟨B, hB, hy.length_eq⟩

/-- A derivable nonterminal is the left-hand side of a rule, whose arity is that of the tuple. -/
theorem yield_root {G : MCFG N T} {A : N} {tup : List (List T)} (h : G.Yield A tup) :
    ∃ r, r ∈ G.rules ∧ r.lhs = A ∧ tup.length = r.yield.length := by
  cases h with
  | rule hr _ => exact ⟨_, hr, rfl, MCFG.evalYield_length _ _⟩

theorem yieldList_set {G : MCFG N T} {Bs : List N}
    {args : List (List (List T))} :
    G.YieldList Bs args → ∀ (i : Nat) (B : N) (t : List (List T)),
      Bs[i]? = some B → G.Yield B t → G.YieldList Bs (args.set i t)
  | MCFG.YieldList.nil, _, _, _, h, _ => by simp at h
  | MCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
    simp at h; subst h
    exact MCFG.YieldList.cons ht hrest
  | MCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
    MCFG.YieldList.cons hy (yieldList_set hrest i B t (by simpa using h) ht)

/-- Replace every argument by a derivable tuple with the same skeleton. -/
theorem yieldList_replace {G : MCFG N T} (Δ : T → Bool) (b : List (List T) → Nat) :
    ∀ {Bs : List N} {args : List (List (List T))}, G.YieldList Bs args →
      (∀ (i : Nat) (B : N) (t : List (List T)), Bs[i]? = some B → args[i]? = some t →
        ∃ t', G.Yield B t' ∧ sk Δ t' = sk Δ t ∧ tl t' ≤ b t) →
      ∃ args', G.YieldList Bs args' ∧ args'.map (sk Δ) = args.map (sk Δ) ∧
        (args'.map tl).sum ≤ (args.map b).sum
  | _, _, MCFG.YieldList.nil, _ => ⟨[], MCFG.YieldList.nil, rfl, by simp⟩
  | _, _, MCFG.YieldList.cons (B := B) (tup := tup) hy hrest, h => by
    obtain ⟨t', hy', hs', hl'⟩ := h 0 B tup rfl rfl
    obtain ⟨args', hyl, hsk, hsum⟩ := yieldList_replace Δ b hrest
      (fun i B t hB ht => h (i + 1) B t (by simpa using hB) (by simpa using ht))
    refine ⟨t' :: args', MCFG.YieldList.cons hy' hyl, by simp [hs', hsk], ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Rebuild the result of a rule from replacement arguments with the same skeletons. -/
theorem rebuild {G : MCFG N T} (Δ : T → Bool) (b : List (List T) → Nat)
    {r : MCFGRule N T} (hr : r ∈ G.rules) {args : List (List (List T))}
    (hargs : G.YieldList r.rhs args)
    (h : ∀ (i : Nat) (B : N) (t : List (List T)), r.rhs[i]? = some B → args[i]? = some t →
        ∃ t', G.Yield B t' ∧ sk Δ t' = sk Δ t ∧ tl t' ≤ b t) :
    ∃ tup', G.Yield r.lhs tup' ∧ sk Δ tup' = sk Δ (MCFG.evalYield args r.yield) ∧
      tl tup' ≤ maxTm G + (args.map b).sum := by
  obtain ⟨args', hyl, hsk, hsum⟩ := yieldList_replace Δ b hargs h
  refine ⟨_, MCFG.Yield.rule hr hyl, sk_evalYield_congr Δ hsk _, ?_⟩
  have h1 := tl_rule_le r (G.rules_wf r hr).2.1 args'
  have h2 := tmCount_le_maxTm G hr
  omega

end MCFGroups.PB
