/-
  Counting: vectors with entries below `p`, the bound for a family of vectors that is
  determined by the coordinates outside a set `K`, the union bound, and the fact that an
  exponential beats a polynomial.  Nothing here refers to lamplighter groups.
-/

namespace MCFGroups.Lamp

/-- All vectors of length `M` with entries below `p`. -/
def vecs (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | M + 1 => (List.range p).flatMap (fun x => (vecs p M).map (fun v => x :: v))

theorem mem_vecs (p M : Nat) (v : List Nat) :
    v ∈ vecs p M ↔ v.length = M ∧ ∀ x ∈ v, x < p := by
  induction M generalizing v with
  | zero =>
    cases v with
    | nil => simp [vecs]
    | cons y w => simp [vecs]
  | succ M ih =>
    cases v with
    | nil => simp [vecs]
    | cons y w =>
      simp only [vecs, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, a, ha, rfl, rfl⟩
        have := (ih a).1 ha
        exact ⟨by omega, hx, this.2⟩
      · rintro ⟨hl, hy, hw⟩
        exact ⟨y, hy, w, (ih w).2 ⟨by omega, hw⟩, rfl, rfl⟩

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx])), Nat.succ_mul]
    omega

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]
    omega

theorem vecs_length (p M : Nat) : (vecs p M).length = p ^ M := by
  induction M with
  | zero => simp [vecs]
  | succ M ih =>
    simp only [vecs]
    rw [length_flatMap_const _ _ (p ^ M) (fun x _ => by simp [ih]), List.length_range,
      Nat.pow_succ, Nat.mul_comm]

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))⟩
    rintro ⟨b, hb, hfb⟩
    have := hf b (by simp [hb]) a (by simp) hfb
    subst this
    exact hl.1 hb

private theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ f x → z ∈ f y → x = y) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun x hx => hf x (by simp [hx]))
      (fun x hx y hy z h1 h2 => hd x (by simp [hx]) y (by simp [hy]) z h1 h2), ?_⟩
    intro z hz w hw hzw
    subst hzw
    rw [List.mem_flatMap] at hw
    obtain ⟨b, hb, hzb⟩ := hw
    have := hd a (by simp) b (by simp [hb]) z hz hzb
    subst this
    exact hl.1 hb

theorem vecs_nodup (p M : Nat) : (vecs p M).Nodup := by
  induction M with
  | zero => simp [vecs]
  | succ M ih =>
    simp only [vecs]
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro x _
      exact nodup_map_of_inj _ _ ih (fun a _ b _ h => by simpa using h)
    · intro x _ y _ z h1 h2
      rw [List.mem_map] at h1 h2
      obtain ⟨a, _, rfl⟩ := h1
      obtain ⟨b, _, hb⟩ := h2
      simp only [List.cons.injEq] at hb
      exact hb.1.symm

/-- A duplicate-free list all of whose members lie in another list is no longer. -/
private theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l l' : List α), l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => by simp
  | a :: l, l', hl, hs => by
    rw [List.nodup_cons] at hl
    have ha : a ∈ l' := hs a (by simp)
    have h := length_le_of_subset l (l'.erase a) hl.2 (by
      intro x hx
      have hxa : x ≠ a := fun h => hl.1 (h ▸ hx)
      rw [List.mem_erase_of_ne hxa]
      exact hs x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at h
    have : 0 < l'.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem length_filter_split {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : P a <;> simp [h] <;> omega

private def proj (M : Nat) (K : List Nat) (v : List Nat) : List Nat :=
  ((List.range M).filter (fun i => decide (i ∉ K))).map (fun i => v.getD i 0)

private theorem proj_length (M : Nat) (K : List Nat) (hK : K.Nodup) (hKM : ∀ x ∈ K, x < M)
    (v : List Nat) : (proj M K v).length = M - K.length := by
  unfold proj
  rw [List.length_map]
  have hs := length_filter_split (fun i => decide (i ∉ K)) (List.range M)
  rw [List.length_range] at hs
  have hin : ((List.range M).filter (fun i => !decide (i ∉ K))).length = K.length := by
    apply Nat.le_antisymm
    · apply length_le_of_subset _ _ (List.nodup_range.sublist (List.filter_sublist))
      intro x hx
      simpa using (List.mem_filter.1 hx).2
    · apply length_le_of_subset _ _ hK
      intro x hx
      rw [List.mem_filter, List.mem_range]
      exact ⟨hKM x hx, by simpa using hx⟩
  omega

private theorem getD_lt (v : List Nat) (p i : Nat) (hv : ∀ x ∈ v, x < p) (hi : i < v.length) :
    v.getD i 0 < p := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hv _ (List.getElem_mem hi)

private theorem getD_ge (v : List Nat) (i : Nat) (hi : v.length ≤ i) : v.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

/-- A duplicate-free family of vectors in which every vector is determined by its
    coordinates outside `K` has at most `p ^ (M - |K|)` members. -/
theorem count_bound (p M : Nat) (K : List Nat) (hK : K.Nodup) (hKM : ∀ x ∈ K, x < M)
    (L : List (List Nat)) (hL : L.Nodup)
    (hmem : ∀ v ∈ L, v.length = M ∧ ∀ x ∈ v, x < p)
    (hinj : ∀ v ∈ L, ∀ v' ∈ L, (∀ i, i ∉ K → v.getD i 0 = v'.getD i 0) → v = v') :
    L.length ≤ p ^ (M - K.length) := by
  rw [← vecs_length p (M - K.length), ← List.length_map (f := proj M K)]
  apply length_le_of_subset
  · apply nodup_map_of_inj _ _ hL
    intro v hv v' hv' he
    apply hinj v hv v' hv'
    intro i hi
    unfold proj at he
    rw [List.map_inj_left] at he
    by_cases him : i < M
    · exact he i (by rw [List.mem_filter, List.mem_range]; exact ⟨him, by simpa using hi⟩)
    · rw [getD_ge v i (by rw [(hmem v hv).1]; omega),
        getD_ge v' i (by rw [(hmem v' hv').1]; omega)]
  · intro w hw
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [mem_vecs]
    refine ⟨proj_length M K hK hKM v, ?_⟩
    intro x hx
    unfold proj at hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_filter, List.mem_range] at hi
    exact getD_lt v p i (hmem v hv).2 (by rw [(hmem v hv).1]; exact hi.1)

private theorem union_aux {κ : Type} (p M Bnd : Nat) (Q : κ → List Nat → Prop) :
    ∀ (cs : List κ), (∀ c ∈ cs, ∀ L : List (List Nat), L.Nodup →
      (∀ v ∈ L, (v.length = M ∧ ∀ x ∈ v, x < p) ∧ Q c v) → L.length ≤ Bnd) →
    ∀ V : List (List Nat), V.Nodup →
      (∀ v ∈ V, (v.length = M ∧ ∀ x ∈ v, x < p) ∧ ∃ c ∈ cs, Q c v) →
      V.length ≤ cs.length * Bnd
  | [], _, V, _, hV => by
    cases V with
    | nil => simp
    | cons v V =>
      obtain ⟨_, c, hc, _⟩ := hV v (by simp)
      simp at hc
  | c :: cs, hQ, V, hnd, hV => by
    classical
    have h1 : (V.filter (fun v => decide (Q c v))).length ≤ Bnd := by
      apply hQ c (by simp) _ (hnd.sublist List.filter_sublist)
      intro v hv
      rw [List.mem_filter] at hv
      exact ⟨(hV v hv.1).1, by simpa using hv.2⟩
    have h2 : (V.filter (fun v => !decide (Q c v))).length ≤ cs.length * Bnd := by
      apply union_aux p M Bnd Q cs (fun c' hc' => hQ c' (by simp [hc'])) _
        (hnd.sublist List.filter_sublist)
      intro v hv
      rw [List.mem_filter] at hv
      obtain ⟨hl, c', hc', hq⟩ := hV v hv.1
      refine ⟨hl, c', ?_, hq⟩
      rw [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact absurd hq (by simpa using hv.2)
      · exact hc'
    have hs := length_filter_split (fun v => decide (Q c v)) V
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- The union bound: if for every configuration at most `Bnd` vectors are bad, and there
    are more than `|Cfgs| * Bnd` vectors, then some vector is bad for no configuration. -/
theorem union_bound {κ : Type} (p M Bnd : Nat) (Cfgs : List κ) (Q : κ → List Nat → Prop)
    (hQ : ∀ c ∈ Cfgs, ∀ L : List (List Nat), L.Nodup →
      (∀ v ∈ L, (v.length = M ∧ ∀ x ∈ v, x < p) ∧ Q c v) → L.length ≤ Bnd)
    (hlt : Cfgs.length * Bnd < p ^ M) :
    ∃ v : List Nat, (v.length = M ∧ ∀ x ∈ v, x < p) ∧ ∀ c ∈ Cfgs, ¬ Q c v := by
  apply Classical.byContradiction
  intro hne
  have h := union_aux p M Bnd Q Cfgs hQ (vecs p M) (vecs_nodup p M) (by
    intro v hv
    have hv' := (mem_vecs p M v).1 hv
    refine ⟨hv', ?_⟩
    apply Classical.byContradiction
    intro hno
    exact hne ⟨v, hv', fun c hc hq => hno ⟨c, hc, hq⟩⟩)
  rw [vecs_length] at h
  omega

/-- An exponential beats a polynomial. -/
theorem exp_beats_poly (K a d L0 : Nat) : ∃ ℓ, L0 ≤ ℓ ∧ K * (a * ℓ + 1) ^ d < 2 ^ ℓ := by
  obtain ⟨c, hc⟩ : ∃ c, c = a + 1 := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = K * c ^ d := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = 2 * d + B + L0 + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = s + s := ⟨_, rfl⟩
  refine ⟨2 ^ m, ?_, ?_⟩
  · have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  · have hB : B < 2 ^ B := Nat.lt_two_pow_self
    have hs : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    -- a * ℓ + 1 ≤ c * ℓ
    have hlin : a * 2 ^ m + 1 ≤ c * 2 ^ m := by
      rw [hc, Nat.succ_mul]; omega
    have step1 : K * (a * 2 ^ m + 1) ^ d ≤ B * 2 ^ (m * d) := by
      have hp : (a * 2 ^ m + 1) ^ d ≤ (c * 2 ^ m) ^ d := Nat.pow_le_pow_left hlin d
      have hq : (c * 2 ^ m) ^ d = c ^ d * 2 ^ (m * d) := by
        rw [Nat.mul_pow, Nat.pow_mul]
      rw [hBd, Nat.mul_assoc, ← hq]
      exact Nat.mul_le_mul_left K hp
    have step2 : B * 2 ^ (m * d) < 2 ^ B * 2 ^ (m * d) :=
      Nat.mul_lt_mul_of_pos_right hB (Nat.two_pow_pos _)
    have step3 : B + m * d ≤ 2 ^ m := by
      have e1 : 2 ^ m = 2 ^ s * 2 ^ s := hm ▸ Nat.pow_add 2 s s
      have e2 : s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul (by omega) (by omega)
      have e3 : s * (2 * d + B) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      have e4 : s * (2 * d + B) = (s + s) * d + s * B := by
        rw [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_add]
      have e5 : B ≤ s * B := Nat.le_mul_of_pos_left B (by omega)
      rw [← hm] at e4
      omega
    have step4 : 2 ^ B * 2 ^ (m * d) ≤ 2 ^ 2 ^ m := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) step3
    omega

/-- All lists of length at most `k` with entries from `X`. -/
def listsLe {β : Type} (X : List β) : Nat → List (List β)
  | 0 => [[]]
  | k + 1 => [] :: X.flatMap (fun x => (listsLe X k).map (fun l => x :: l))

theorem mem_listsLe {β : Type} (X : List β) (k : Nat) (l : List β)
    (hl : l.length ≤ k) (hX : ∀ x ∈ l, x ∈ X) : l ∈ listsLe X k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [listsLe]
    | cons y w => simp at hl
  | succ k ih =>
    cases l with
    | nil => simp [listsLe]
    | cons y w =>
      simp only [listsLe]
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨y, hX y (by simp), ?_⟩
      rw [List.mem_map]
      refine ⟨w, ih w (by simp at hl; omega) (fun x hx => hX x (by simp [hx])), rfl⟩

theorem listsLe_length {β : Type} (X : List β) (k : Nat) :
    (listsLe X k).length ≤ (X.length + 1) ^ k := by
  induction k with
  | zero => simp [listsLe]
  | succ k ih =>
    simp only [listsLe, List.length_cons]
    have h := length_flatMap_le X (fun x => (listsLe X k).map (fun l => x :: l))
      ((X.length + 1) ^ k) (fun x _ => by rw [List.length_map]; exact ih)
    have hq : 0 < (X.length + 1) ^ k := Nat.pow_pos (by omega)
    rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_comm]
    omega

end MCFGroups.Lamp
