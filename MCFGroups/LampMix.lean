/-
  For a fixed shape, a bad vector is determined by its coordinates outside a large set:
  the mixed block of columns and the diagonal system of lamp equations.
-/
import MCFGroups.LampWord

namespace MCFGroups.Lamp

/-! ### List lemmas -/

private theorem countP_or_le {α : Type} (p q : α → Bool) (L : List α) :
    L.countP (fun x => p x || q x) ≤ L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countP_le_one {α : Type} (q : α → Bool) (L : List α) (hL : L.Nodup)
    (hu : ∀ x x', q x = true → q x' = true → x = x') : L.countP q ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.countP_cons]
    by_cases ha : q a = true
    · have h0 : L.countP q = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hqx
        have := hu x a hqx ha
        subst this
        exact hL.1 hx
      simp [ha, h0]
    · have := ih hL.2
      simp [ha]; omega

private theorem countP_any_le {α β : Type} (L : List α) (hL : L.Nodup) (r : β → α → Bool)
    (hu : ∀ e x x', r e x = true → r e x' = true → x = x') :
    ∀ E : List β, L.countP (fun x => E.any (fun e => r e x)) ≤ E.length
  | [] => by simp
  | e :: E => by
    have h1 := countP_or_le (r e) (fun x => E.any (fun e => r e x)) L
    have h2 := countP_le_one (r e) L hL (hu e)
    have h3 := countP_any_le L hL r hu E
    simp only [List.any_cons, List.length_cons]
    omega

/-- The indicator of a boolean. -/
private def ind (b : Bool) : Nat := cond b 1 0

private theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

private theorem countP_eq_sum {α : Type} (q : α → Bool) (L : List α) :
    L.countP q = (L.map (fun x => ind (q x))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases q a <;> simp [ind] <;> omega

private theorem sum_map_add_nat {α : Type} (f g : α → Nat) (L : List α) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_zero_nat {α : Type} (f : α → Nat) (L : List α) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sum_comm_nat {α β : Type} (F : α → β → Nat) (L1 : List α) (L2 : List β) :
    (L1.map (fun a => (L2.map (fun b => F a b)).sum)).sum =
      (L2.map (fun b => (L1.map (fun a => F a b)).sum)).sum := by
  induction L1 with
  | nil => simp only [List.map_nil, List.sum_nil]; rw [sum_map_zero_nat]; intros; rfl
  | cons a L1 ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add_nat (fun b => F a b) (fun b => (L1.map (fun a => F a b)).sum), ih]

private theorem sum_le_sum_nat {α : Type} (f g : α → Nat) (L : List α) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_const_nat {α : Type} (c : Nat) (L : List α) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sum_ite_nat {α : Type} (q : α → Bool) (c : Nat) (L : List α) :
    (L.map (fun x => if q x then c else 0)).sum = L.countP q * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases q a <;> simp [Nat.add_mul] <;> omega

private theorem sum_range_blocks (F : Nat → Nat) (ℓ : Nat) :
    ∀ B : Nat, ((List.range (B * ℓ)).map F).sum =
      ((List.range B).map (fun g => ((List.range ℓ).map (fun o => F (g * ℓ + o))).sum)).sum
  | 0 => by simp
  | B + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append_nat, sum_range_blocks F ℓ B,
      List.range_succ, List.map_append, List.sum_append_nat, List.map_map]
    simp [Function.comp_def]

private theorem sum_map_zero_int {α : Type} (f : α → Int) (L : List α) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

private theorem exists_of_sum_ne_zero_int {α : Type} (f : α → Int) (L : List α)
    (h : (L.map f).sum ≠ 0) : ∃ x ∈ L, f x ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply sum_map_zero_int
  intro x hx
  apply Classical.byContradiction
  intro hx0
  exact hn ⟨x, hx, hx0⟩

private theorem sum_one_nodup_int {α : Type} (G : α → Int) (L : List α) (hL : L.Nodup) (a : α)
    (ha : a ∈ L) (h : ∀ x ∈ L, x ≠ a → G x = 0) : (L.map G).sum = G a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hb : b = a
    · subst hb
      rw [sum_map_zero_int G L (fun x hx => h x (List.mem_cons_of_mem _ hx)
        (fun e => hL.1 (e ▸ hx)))]
      omega
    · have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hb
        · exact e
      rw [h b List.mem_cons_self hb, ih hL.2 ha' (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      omega

/-- A sum over sorted, pairwise disjoint intervals in which every non-zero term overlaps
    the interval of `a`. -/
private theorem sum_one_sorted_int (G : Nat × Nat × Int → Int) (L : List (Nat × Nat × Int))
    (hL : L.Pairwise (fun x y => x.2.1 ≤ y.1)) (a : Nat × Nat × Int) (ha : a ∈ L)
    (h : ∀ x ∈ L, G x ≠ 0 → ∃ s, x.1 ≤ s ∧ s < x.2.1 ∧ a.1 ≤ s ∧ s < a.2.1) :
    (L.map G).sum = G a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.pairwise_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with e | e
    · subst e
      rw [sum_map_zero_int G L]
      · omega
      intro x hx
      apply Classical.byContradiction
      intro hx0
      obtain ⟨s, h1, h2, h3, h4⟩ := h x (List.mem_cons_of_mem _ hx) hx0
      have := hL.1 x hx
      omega
    · have hb : G b = 0 := by
        apply Classical.byContradiction
        intro hb0
        obtain ⟨s, h1, h2, h3, h4⟩ := h b List.mem_cons_self hb0
        have := hL.1 a e
        omega
      rw [hb, ih hL.2 e (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      omega

private theorem cast_sum_int {α : Type} (f : α → Nat) (L : List α) :
    (((L.map f).sum : Nat) : Int) = (L.map (fun x => (f x : Int))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; push_cast; rw [ih]

private theorem sum_sub_int {α : Type} (f g : α → Int) (L : List α) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem eq_of_dvd_sub (p : Nat) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hap : a < p)
    (hbp : b < p) (h : (p : Int) ∣ a - b) : a = b := by
  apply Classical.byContradiction
  intro hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hlt
  · have h' : (p : Int) ∣ b - a := by
      have := Int.dvd_neg.mpr h
      rwa [Int.neg_sub] at this
    have := Int.le_of_dvd (by omega) h'
    omega
  · have := Int.le_of_dvd (by omega) h
    omega

private theorem mod_neg_inj (p a a' : Nat) (ha : a < p) (ha' : a' < p)
    (h : (p - a) % p = (p - a') % p) : a = a' := by
  have hp : 0 < p := by omega
  by_cases h0 : a = 0
  · by_cases h0' : a' = 0
    · omega
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · by_cases h0' : a' = 0
    · rw [h0', Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

private theorem divmod_unique (n a r b s : Nat) (hr : r < n) (hs : s < n)
    (h : a * n + r = b * n + s) : a = b ∧ r = s := by
  have hn : 0 < n := by omega
  have e1 : (a * n + r) / n = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr]; omega
  have e2 : (b * n + s) / n = b := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hs]; omega
  have hab : a = b := by rw [← e1, ← e2, h]
  subst hab
  omega

private theorem mod_two_n (n i r : Nat) (hr : r < 2 * n) : (2 * n * i + r) % (2 * n) = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-! ### The tiling by arcs and context pieces -/

private def totF (s : Nat) (es : List (Nat × List LSym × Nat)) : Nat :=
  s + (es.map (fun e => e.1 + e.2.2)).sum

private theorem totF_cons (s a c : Nat) (r : List LSym) (es : List (Nat × List LSym × Nat)) :
    totF s ((a, r, c) :: es) = totF (s + a + c) es := by
  simp only [totF, List.map_cons, List.sum_cons]; omega

private theorem totF_ge (s : Nat) (es : List (Nat × List LSym × Nat)) : s ≤ totF s es := by
  simp only [totF]; omega

private theorem arcsFrom_length (s : Nat) (es : List (Nat × List LSym × Nat)) :
    (arcsFrom s es).length = es.length := by
  induction es generalizing s with
  | nil => simp [arcsFrom]
  | cons e es ih => obtain ⟨a, r, c⟩ := e; simp [arcsFrom, ih]

private theorem piecesFrom_length (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) :
    (piecesFrom n s δ es).length = es.length := by
  induction es generalizing s δ with
  | nil => simp [piecesFrom]
  | cons e es ih => obtain ⟨a, r, c⟩ := e; simp [piecesFrom, ih]

private theorem arcsFrom_bounds (s : Nat) (es : List (Nat × List LSym × Nat)) :
    ∀ ar ∈ arcsFrom s es, s ≤ ar.1 ∧ ar.1 ≤ ar.2 ∧ ar.2 ≤ totF s es := by
  induction es generalizing s with
  | nil => simp [arcsFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    intro ar har
    simp only [arcsFrom, List.mem_cons] at har
    rw [totF_cons]
    have := totF_ge (s + a + c) es
    rcases har with rfl | har
    · simp; omega
    · have := ih (s + a + c) ar har; omega

private theorem piecesFrom_bounds (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) :
    ∀ pc ∈ piecesFrom n s δ es, s ≤ pc.1 ∧ pc.1 ≤ pc.2.1 ∧ pc.2.1 ≤ totF s es := by
  induction es generalizing s δ with
  | nil => simp [piecesFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    intro pc hpc
    simp only [piecesFrom, List.mem_cons] at hpc
    rw [totF_cons]
    have := totF_ge (s + a + c) es
    rcases hpc with rfl | hpc
    · simp; omega
    · have := ih _ _ pc hpc; omega

private theorem arcsFrom_pairwise (s : Nat) (es : List (Nat × List LSym × Nat)) :
    (arcsFrom s es).Pairwise (fun x y => x.2 ≤ y.1) := by
  induction es generalizing s with
  | nil => simp [arcsFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    simp only [arcsFrom, List.pairwise_cons]
    refine ⟨?_, ih _⟩
    intro ar har
    have := arcsFrom_bounds _ es ar har
    simp; omega

private theorem piecesFrom_pairwise (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) :
    (piecesFrom n s δ es).Pairwise (fun x y => x.2.1 ≤ y.1) := by
  induction es generalizing s δ with
  | nil => simp [piecesFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    simp only [piecesFrom, List.pairwise_cons]
    refine ⟨?_, ih _ _⟩
    intro pc hpc
    have := piecesFrom_bounds n _ _ es pc hpc
    simp; omega

private theorem arc_piece_from (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) :
    ∀ ar ∈ arcsFrom s es, ∀ pc ∈ piecesFrom n s δ es, ar.2 ≤ pc.1 ∨ pc.2.1 ≤ ar.1 := by
  induction es generalizing s δ with
  | nil => simp [arcsFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    intro ar har pc hpc
    simp only [arcsFrom, piecesFrom, List.mem_cons] at har hpc
    rcases har with rfl | har <;> rcases hpc with rfl | hpc
    · simp
    · have := piecesFrom_bounds n _ _ es pc hpc; simp; omega
    · have := arcsFrom_bounds _ es ar har; simp; omega
    · exact ih _ _ ar har pc hpc

private theorem start_mem (s : Nat) (es : List (Nat × List LSym × Nat)) :
    s ∈ (arcsFrom s es).map Prod.fst ∨ s = totF s es := by
  cases es with
  | nil => right; simp [totF]
  | cons e es => obtain ⟨a, r, c⟩ := e; left; simp [arcsFrom]

private theorem piece_end_from (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) :
    ∀ pc ∈ piecesFrom n s δ es, pc.2.1 ∈ (arcsFrom s es).map Prod.fst ∨ pc.2.1 = totF s es := by
  induction es generalizing s δ with
  | nil => simp [piecesFrom]
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    intro pc hpc
    simp only [piecesFrom, List.mem_cons] at hpc
    rw [totF_cons]
    simp only [arcsFrom, List.map_cons, List.mem_cons]
    rcases hpc with rfl | hpc
    · rcases start_mem (s + a + c) es with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases ih _ _ pc hpc with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

private theorem cover_from (n s : Nat) (δ : Int) (es : List (Nat × List LSym × Nat)) (x : Nat)
    (h1 : s ≤ x) (h2 : x < totF s es) (h3 : ∀ ar ∈ arcsFrom s es, ¬(ar.1 ≤ x ∧ x < ar.2)) :
    ∃ pc ∈ piecesFrom n s δ es, pc.1 ≤ x ∧ x < pc.2.1 := by
  induction es generalizing s δ with
  | nil => simp [totF] at h2; omega
  | cons e es ih =>
    obtain ⟨a, r, c⟩ := e
    rw [totF_cons] at h2
    simp only [arcsFrom, List.mem_cons, forall_eq_or_imp] at h3
    have hx : s + a ≤ x := by
      apply Classical.byContradiction; intro hn; exact h3.1 ⟨by omega, by omega⟩
    by_cases hc : x < s + a + c
    · refine ⟨(s + a, s + a + c, δ + disp r - (dS n (s + a) - dS n s)), ?_, ?_, ?_⟩
      · simp [piecesFrom]
      · show s + a ≤ x; omega
      · show x < s + a + c; omega
    · obtain ⟨pc, hpc, hh⟩ := ih (s + a + c) (δ + disp r - (dS n (s + a) - dS n s)) (by omega) h2 h3.2
      exact ⟨pc, by simp only [piecesFrom, List.mem_cons]; exact Or.inr hpc, hh⟩

/-! Versions for a whole shape. -/

private def tot (κ : Shape) : Nat := totF κ.1 κ.2

private def ends (κ : Shape) : List Nat := (arcs κ).flatMap (fun ar => [ar.1, ar.2])

private def inArc (κ : Shape) (x : Nat) : Bool :=
  (arcs κ).any (fun ar => decide (ar.1 ≤ x ∧ x < ar.2))

private theorem length_flatMap_two {α β : Type} (f g : α → β) (L : List α) :
    (L.flatMap (fun x => [f x, g x])).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]; omega

private theorem ends_length (κ : Shape) : (ends κ).length = 2 * κ.2.length := by
  rw [ends, length_flatMap_two, arcs, arcsFrom_length]

private theorem excs_length (n : Nat) (κ : Shape) : (excs n κ).length = 2 * (κ.2.length + 1) := by
  rw [excs, length_flatMap_two, pieces, List.length_cons, piecesFrom_length]

private theorem mem_ends (κ : Shape) (e : Nat) :
    e ∈ ends κ ↔ ∃ ar ∈ arcs κ, e = ar.1 ∨ e = ar.2 := by
  simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem inArc_iff (κ : Shape) (x : Nat) :
    inArc κ x = true ↔ ∃ ar ∈ arcs κ, ar.1 ≤ x ∧ x < ar.2 := by
  simp [inArc, List.any_eq_true]

private theorem pieces_pairwise (n : Nat) (κ : Shape) :
    (pieces n κ).Pairwise (fun x y => x.2.1 ≤ y.1) := by
  simp only [pieces, List.pairwise_cons]
  refine ⟨?_, piecesFrom_pairwise n _ _ _⟩
  intro pc hpc
  exact (piecesFrom_bounds n _ _ _ pc hpc).1

/-- A position in an arc lies in no context piece. -/
private theorem not_piece_of_arc (n : Nat) (κ : Shape) (x : Nat) (hx : inArc κ x = true)
    (pc : Nat × Nat × Int) (hpc : pc ∈ pieces n κ) : ¬(pc.1 ≤ x ∧ x < pc.2.1) := by
  rw [inArc_iff] at hx
  obtain ⟨ar, har, h1, h2⟩ := hx
  simp only [pieces, List.mem_cons] at hpc
  rcases hpc with rfl | hpc
  · have := (arcsFrom_bounds _ _ ar har).1
    simp; omega
  · have := arc_piece_from n _ _ _ ar har pc hpc
    omega

private theorem piece_end (n : Nat) (κ : Shape) :
    ∀ pc ∈ pieces n κ, pc.2.1 ∈ ends κ ∨ pc.2.1 = tot κ := by
  intro pc hpc
  have key : pc.2.1 ∈ (arcs κ).map Prod.fst ∨ pc.2.1 = tot κ := by
    simp only [pieces, List.mem_cons] at hpc
    rcases hpc with rfl | hpc
    · exact start_mem κ.1 κ.2
    · exact piece_end_from n _ _ _ pc hpc
  rcases key with h | h
  · left
    rw [mem_ends]
    obtain ⟨ar, har, he⟩ := List.mem_map.mp h
    exact ⟨ar, har, Or.inl he.symm⟩
  · exact Or.inr h

private theorem cover (n : Nat) (κ : Shape) (x : Nat) (h1 : x < tot κ) (h2 : inArc κ x = false) :
    ∃ pc ∈ pieces n κ, pc.1 ≤ x ∧ x < pc.2.1 := by
  by_cases hx : x < κ.1
  · exact ⟨_, List.mem_cons_self, by simp, by simpa using hx⟩
  · have h3 : ∀ ar ∈ arcsFrom κ.1 κ.2, ¬(ar.1 ≤ x ∧ x < ar.2) := by
      intro ar har hh
      have : inArc κ x = true := (inArc_iff κ x).mpr ⟨ar, har, hh⟩
      rw [h2] at this; exact Bool.noConfusion this
    obtain ⟨pc, hpc, hh⟩ := cover_from n κ.1 0 κ.2 x (by omega) h1 h3
    exact ⟨pc, List.mem_cons_of_mem _ hpc, hh⟩

/-- Membership in arcs changes only at an end point of an arc. -/
private theorem step_ends (κ : Shape) (x : Nat) (h : inArc κ x ≠ inArc κ (x + 1)) :
    x + 1 ∈ ends κ := by
  rw [mem_ends]
  cases h1 : inArc κ x <;> cases h2 : inArc κ (x + 1) <;> rw [h1, h2] at h
  · exact absurd rfl h
  · obtain ⟨ar, har, ha, hb⟩ := (inArc_iff κ _).mp h2
    refine ⟨ar, har, Or.inl ?_⟩
    apply Classical.byContradiction; intro hne
    have : inArc κ x = true := (inArc_iff κ _).mpr ⟨ar, har, by omega, by omega⟩
    rw [h1] at this; exact Bool.noConfusion this
  · obtain ⟨ar, har, ha, hb⟩ := (inArc_iff κ _).mp h1
    refine ⟨ar, har, Or.inr ?_⟩
    apply Classical.byContradiction; intro hne
    have : inArc κ (x + 1) = true := (inArc_iff κ _).mpr ⟨ar, har, by omega, by omega⟩
    rw [h2] at this; exact Bool.noConfusion this
  · exact absurd rfl h

/-- The arcs are disjoint: a position lies in at most one of them. -/
private theorem sum_arcs_indicator (L : List (Nat × Nat)) (hL : L.Pairwise (fun x y => x.2 ≤ y.1))
    (x : Nat) :
    (L.map (fun ar => ind (decide (ar.1 ≤ x ∧ x < ar.2)))).sum =
      ind (L.any (fun ar => decide (ar.1 ≤ x ∧ x < ar.2))) := by
  induction L with
  | nil => simp [ind]
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    have ih' := ih hL.2
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    have key : decide (a.1 ≤ x ∧ x < a.2) = true →
        L.any (fun ar => decide (ar.1 ≤ x ∧ x < ar.2)) = false := by
      intro ha
      rw [Bool.eq_false_iff]
      intro hh
      obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp hh
      have := hL.1 b hb
      simp at hb' ha
      omega
    rw [ih']
    revert key
    generalize L.any (fun ar => decide (ar.1 ≤ x ∧ x < ar.2)) = A
    generalize decide (a.1 ≤ x ∧ x < a.2) = d
    intro key
    cases d <;> cases A <;> simp [ind] at key ⊢

/-! ### Blocks of columns and the mixed block -/

/-- The block `g` (columns `g ℓ ≤ · < g ℓ + ℓ`) contains the column of an end point. -/
private def dirty (κ : Shape) (n ℓ g : Nat) : Bool :=
  (ends κ).any (fun e => decide (g * ℓ ≤ e % (2 * n) ∧ e % (2 * n) < g * ℓ + ℓ))

private theorem not_ends_of_clean (κ : Shape) (n ℓ g : Nat) (hc : dirty κ n ℓ g = false)
    (i o : Nat) (ho : o < ℓ) (hgn : g * ℓ + ℓ ≤ n) : 2 * n * i + (g * ℓ + o) ∉ ends κ := by
  intro he
  have hm := mod_two_n n i (g * ℓ + o) (by omega)
  have : dirty κ n ℓ g = true := by
    simp only [dirty, List.any_eq_true]
    exact ⟨_, he, by rw [hm]; simp; omega⟩
  rw [hc] at this; exact Bool.noConfusion this

/-- On a clean block, membership in arcs is the same for all columns of a pass. -/
private theorem uniform (κ : Shape) (n ℓ g : Nat) (hc : dirty κ n ℓ g = false)
    (hgn : g * ℓ + ℓ ≤ n) (i : Nat) :
    ∀ o, o < ℓ → inArc κ (2 * n * i + (g * ℓ + o)) = inArc κ (2 * n * i + g * ℓ)
  | 0, _ => rfl
  | o + 1, ho => by
    rw [← uniform κ n ℓ g hc hgn i o (by omega)]
    apply Classical.byContradiction
    intro hne
    have := step_ends κ (2 * n * i + (g * ℓ + o)) (fun e => hne e.symm)
    exact not_ends_of_clean κ n ℓ g hc i (o + 1) ho hgn (by
      have e : 2 * n * i + (g * ℓ + o) + 1 = 2 * n * i + (g * ℓ + (o + 1)) := by omega
      rw [e] at this; exact this)

/-- On a clean block, the cells of a pass that start in a context piece all lie in it. -/
private theorem piece_uniform (n ℓ g : Nat) (κ : Shape) (hc : dirty κ n ℓ g = false)
    (hgn : g * ℓ + ℓ ≤ n) (i : Nat) (htot : 2 * n * i + n ≤ tot κ)
    (pc : Nat × Nat × Int) (hpc : pc ∈ pieces n κ)
    (h0 : pc.1 ≤ 2 * n * i + g * ℓ ∧ 2 * n * i + g * ℓ < pc.2.1) :
    ∀ o, o < ℓ → pc.1 ≤ 2 * n * i + (g * ℓ + o) ∧ 2 * n * i + (g * ℓ + o) < pc.2.1
  | 0, _ => h0
  | o + 1, ho => by
    have ih := piece_uniform n ℓ g κ hc hgn i htot pc hpc h0 o (by omega)
    have hne := not_ends_of_clean κ n ℓ g hc i (o + 1) ho hgn
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (2 * n * i + (g * ℓ + (o + 1))) pc.2.1 with h | h
    · exact h
    · exfalso
      have heq : pc.2.1 = 2 * n * i + (g * ℓ + (o + 1)) := by omega
      rcases piece_end n κ pc hpc with h1 | h1
      · rw [heq] at h1; exact hne h1
      · omega

private theorem block_unique (ℓ m g g' : Nat) (h : g * ℓ ≤ m ∧ m < g * ℓ + ℓ)
    (h' : g' * ℓ ≤ m ∧ m < g' * ℓ + ℓ) : g = g' := by
  have e1 : m / ℓ = g := Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)
  have e2 : m / ℓ = g' := Nat.div_eq_of_lt_le h'.1 (by rw [Nat.succ_mul]; exact h'.2)
  omega

private theorem dirty_count (κ : Shape) (n ℓ B : Nat) :
    (List.range B).countP (dirty κ n ℓ) ≤ (ends κ).length := by
  apply countP_any_le (List.range B) List.nodup_range
    (fun e g => decide (g * ℓ ≤ e % (2 * n) ∧ e % (2 * n) < g * ℓ + ℓ))
  intro e x x' hx hx'
  simp only [decide_eq_true_eq] at hx hx'
  exact block_unique ℓ _ x x' hx hx'

/-- A function of the cells that is at most one and vanishes on clean blocks has a small
    sum. -/
private theorem count_dirty (κ : Shape) (n ℓ B P : Nat) (h : Nat → Nat → Nat)
    (h1 : ∀ i j, h i j ≤ 1)
    (h0 : ∀ i g o, i < P → g < B → dirty κ n ℓ g = false → o < ℓ → h i (g * ℓ + o) = 0) :
    ((List.range P).map (fun i => ((List.range (B * ℓ)).map (fun j => h i j)).sum)).sum ≤
      P * ((ends κ).length * ℓ) := by
  have row : ∀ i, i < P →
      ((List.range (B * ℓ)).map (fun j => h i j)).sum ≤ (ends κ).length * ℓ := by
    intro i hi
    rw [sum_range_blocks]
    have hle := sum_le_sum_nat
      (fun g => ((List.range ℓ).map (fun o => h i (g * ℓ + o))).sum)
      (fun g => if dirty κ n ℓ g then ℓ else 0) (List.range B) (by
        intro g hg
        rw [List.mem_range] at hg
        cases hd : dirty κ n ℓ g
        · simp only [Bool.false_eq_true, ite_false]
          apply Nat.le_of_eq
          apply sum_map_zero_nat
          intro o ho
          exact h0 i g o hi hg hd (List.mem_range.mp ho)
        · simp only [ite_true]
          have := sum_le_sum_nat (fun o => h i (g * ℓ + o)) (fun _ => 1) (List.range ℓ)
            (fun o _ => h1 _ _)
          rw [sum_const_nat, List.length_range] at this
          omega)
    rw [sum_ite_nat] at hle
    have := Nat.mul_le_mul_right ℓ (dirty_count κ n ℓ B)
    omega
  have := sum_le_sum_nat _ (fun _ => (ends κ).length * ℓ) (List.range P)
    (fun i hi => row i (List.mem_range.mp hi))
  rw [sum_const_nat, List.length_range] at this
  exact this

/-- Membership in arcs changes between two positions only across an end point. -/
private theorem change (κ : Shape) :
    ∀ d x, inArc κ x ≠ inArc κ (x + d) → ∃ e ∈ ends κ, x < e ∧ e ≤ x + d
  | 0, x, h => absurd rfl h
  | d + 1, x, h => by
    by_cases h' : inArc κ x = inArc κ (x + d)
    · have := step_ends κ (x + d) (by rw [← h']; exact h)
      exact ⟨x + d + 1, this, by omega, by omega⟩
    · obtain ⟨e, he, h1, h2⟩ := change κ d x h'
      exact ⟨e, he, h1, by omega⟩

private theorem arithA (k c B X S : Nat) (hB : B = 2 * k * c + 6 * k + 1) (hX : 1 ≤ X)
    (hS : S ≤ 2 * k * X) (h : B * X ≤ c * S) : False := by
  have e1 : c * S ≤ c * (2 * k * X) := Nat.mul_le_mul_left c hS
  have e2 : c * (2 * k * X) = 2 * k * c * X := by
    rw [Nat.mul_comm (2 * k) c, ← Nat.mul_assoc, Nat.mul_comm c (2 * k)]
  have e3 : B * X = 2 * k * c * X + 6 * k * X + X := by
    rw [hB, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

private theorem arithB (k c B X S R : Nat) (hB : B = 2 * k * c + 6 * k + 1) (hX : 1 ≤ X)
    (hR : R ≤ 2 * k * X) (hRS : R + S = B * X) (h : 3 * S ≤ 2 * (B * X)) : False := by
  have e3 : B * X = 2 * k * c * X + 6 * k * X + X := by
    rw [hB, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have e4 : 6 * k * X = 6 * (k * X) := Nat.mul_assoc 6 k X
  have e5 : 2 * k * X = 2 * (k * X) := Nat.mul_assoc 2 k X
  omega

/-- **The mixed block.**  Some clean block has a pass in an arc and a pass outside the
    arcs. -/
private theorem mixed_block (k c ℓ P B n : Nat) (κ : Shape) (_hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hP : P = 2 * k + 1) (hB : B = 2 * k * c + 6 * k + 1) (hn : n = B * ℓ)
    (hlen : κ.2.length ≤ k)
    (h1 : P * n ≤ c * ((List.range P).map (fun i =>
      ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum)
    (h2 : 3 * ((List.range P).map (fun i =>
      ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum ≤ 2 * (P * n)) :
    ∃ g, g < B ∧ dirty κ n ℓ g = false ∧ ∃ i1, i1 < P ∧ ∃ i2, i2 < P ∧
      inArc κ (2 * n * i1 + g * ℓ) = true ∧ inArc κ (2 * n * i2 + g * ℓ) = false := by
  apply Classical.byContradiction
  intro H
  have hE : (ends κ).length ≤ 2 * k := by rw [ends_length]; omega
  have hX : 1 ≤ P * ℓ := by
    have := Nat.mul_le_mul (show 1 ≤ P by omega) hℓ; simpa using this
  have hPn : P * n = B * (P * ℓ) := by rw [hn, Nat.mul_left_comm]
  have hgn : ∀ g, g < B → g * ℓ + ℓ ≤ n := by
    intro g hg; rw [hn, ← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ hg
  have hbound : P * ((ends κ).length * ℓ) ≤ 2 * k * (P * ℓ) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_right (P * ℓ) hE
  by_cases hT : ∃ g, g < B ∧ dirty κ n ℓ g = false ∧ ∃ i, i < P ∧
      inArc κ (2 * n * i + g * ℓ) = true
  · by_cases hF : ∃ g, g < B ∧ dirty κ n ℓ g = false ∧ ∃ i, i < P ∧
        inArc κ (2 * n * i + g * ℓ) = false
    · obtain ⟨g1, hg1, hc1, i1, hi1, ht1⟩ := hT
      obtain ⟨g2, hg2, hc2, i2, hi2, ht2⟩ := hF
      have all1 : ∀ i, i < P → inArc κ (2 * n * i + g1 * ℓ) = true := by
        intro i hi
        cases hh : inArc κ (2 * n * i + g1 * ℓ)
        · exact absurd ⟨g1, hg1, hc1, i1, hi1, i, hi, ht1, hh⟩ H
        · rfl
      have all2 : ∀ i, i < P → inArc κ (2 * n * i + g2 * ℓ) = false := by
        intro i hi
        cases hh : inArc κ (2 * n * i + g2 * ℓ)
        · rfl
        · exact absurd ⟨g2, hg2, hc2, i, hi, i2, hi2, hh, ht2⟩ H
      have hpass : ∀ i, i < P → ∃ e ∈ ends κ, e / (2 * n) = i := by
        intro i hi
        have a1 := all1 i hi
        have a2 := all2 i hi
        have b1 := hgn g1 hg1
        have b2 := hgn g2 hg2
        have key : ∃ e ∈ ends κ, 2 * n * i ≤ e ∧ e < 2 * n * i + 2 * n := by
          rcases Nat.le_total (g1 * ℓ) (g2 * ℓ) with hle | hle
          · obtain ⟨e, he, e1, e2⟩ := change κ (g2 * ℓ - g1 * ℓ) (2 * n * i + g1 * ℓ) (by
              have : 2 * n * i + g1 * ℓ + (g2 * ℓ - g1 * ℓ) = 2 * n * i + g2 * ℓ := by omega
              rw [this, a1, a2]; simp)
            exact ⟨e, he, by omega, by omega⟩
          · obtain ⟨e, he, e1, e2⟩ := change κ (g1 * ℓ - g2 * ℓ) (2 * n * i + g2 * ℓ) (by
              have : 2 * n * i + g2 * ℓ + (g1 * ℓ - g2 * ℓ) = 2 * n * i + g1 * ℓ := by omega
              rw [this, a1, a2]; simp)
            exact ⟨e, he, by omega, by omega⟩
        obtain ⟨e, he, e1, e2⟩ := key
        refine ⟨e, he, Nat.div_eq_of_lt_le ?_ ?_⟩
        · rw [Nat.mul_comm]; exact e1
        · rw [Nat.succ_mul, Nat.mul_comm]; exact e2
      have hc := countP_any_le (List.range P) List.nodup_range
        (fun e i => decide (e / (2 * n) = i)) (by
          intro e x x' hx hx'; simp only [decide_eq_true_eq] at hx hx'; omega) (ends κ)
      have hall : (List.range P).countP
          (fun i => (ends κ).any (fun e => decide (e / (2 * n) = i))) = P := by
        have := (List.countP_eq_length (p := fun i => (ends κ).any (fun e => decide (e / (2 * n) = i)))
          (l := List.range P)).mpr (by
            intro i hi
            obtain ⟨e, he, he'⟩ := hpass i (List.mem_range.mp hi)
            exact List.any_eq_true.mpr ⟨e, he, by simp [he']⟩)
        rw [this, List.length_range]
      omega
    · -- every clean block lies in arcs
      have hR := count_dirty κ n ℓ B P (fun i j => 1 - ind (inArc κ (2 * n * i + j)))
        (fun _ _ => by omega) (by
          intro i g o hi hg hc ho
          show 1 - ind (inArc κ (2 * n * i + (g * ℓ + o))) = 0
          rw [uniform κ n ℓ g hc (hgn g hg) i o ho]
          cases hh : inArc κ (2 * n * i + g * ℓ)
          · exact absurd ⟨g, hg, hc, i, hi, hh⟩ hF
          · simp [ind])
      rw [← hn] at hR
      have row : ∀ i, ((List.range n).map (fun j => 1 - ind (inArc κ (2 * n * i + j)))).sum +
          ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum = n := by
        intro i
        rw [← sum_map_add_nat, List.map_congr_left (g := fun _ => 1) (by
          intro j _; have := ind_le_one (inArc κ (2 * n * i + j)); omega),
          sum_const_nat, List.length_range]; omega
      have hRS := sum_map_add_nat
        (fun i => ((List.range n).map (fun j => 1 - ind (inArc κ (2 * n * i + j)))).sum)
        (fun i => ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum) (List.range P)
      rw [List.map_congr_left (g := fun _ => n) (fun i _ => row i), sum_const_nat,
        List.length_range] at hRS
      exact arithB k c B (P * ℓ) ((List.range P).map (fun i =>
        ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum _ hB hX (Nat.le_trans hR hbound) (by rw [← hPn]; omega)
        (by rw [← hPn]; exact h2)
  · -- every clean block lies outside the arcs
    have hS := count_dirty κ n ℓ B P (fun i j => ind (inArc κ (2 * n * i + j)))
      (fun _ _ => ind_le_one _) (by
        intro i g o hi hg hc ho
        show ind (inArc κ (2 * n * i + (g * ℓ + o))) = 0
        rw [uniform κ n ℓ g hc (hgn g hg) i o ho]
        cases hh : inArc κ (2 * n * i + g * ℓ)
        · simp [ind]
        · exact absurd ⟨g, hg, hc, i, hi, hh⟩ hT)
    rw [← hn] at hS
    exact arithA k c B (P * ℓ) _ hB hX (Nat.le_trans hS hbound) (by rw [← hPn]; exact h1)

/-! ### Facts about a shape that has a bad vector -/

private theorem arcs_cells (P n : Nat) (κ : Shape) :
    ((arcs κ).map (fun ar => cellsIn P n ar.1 ar.2)).sum =
      ((List.range P).map (fun i =>
        ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum := by
  have h0 : ∀ ar : Nat × Nat, cellsIn P n ar.1 ar.2 =
      ((List.range P).map (fun i => ((List.range n).map (fun j =>
        ind (decide (ar.1 ≤ 2 * n * i + j ∧ 2 * n * i + j < ar.2)))).sum)).sum := by
    intro ar
    simp only [cellsIn, countP_eq_sum]
  rw [List.map_congr_left (fun ar _ => h0 ar)]
  rw [sum_comm_nat (fun (ar : Nat × Nat) (i : Nat) => ((List.range n).map (fun j =>
        ind (decide (ar.1 ≤ 2 * n * i + j ∧ 2 * n * i + j < ar.2)))).sum)]
  apply congrArg
  apply List.map_congr_left
  intro i _
  rw [sum_comm_nat (fun (ar : Nat × Nat) (j : Nat) => ind (decide (ar.1 ≤ 2 * n * i + j ∧ 2 * n * i + j < ar.2)))]
  apply congrArg
  apply List.map_congr_left
  intro j _
  exact sum_arcs_indicator _ (arcsFrom_pairwise _ _) _

private theorem bad_facts (p k c P n : Nat) (κ : Shape) (v : List Nat) (hn1 : 1 ≤ n)
    (h : Bad p k c P n κ v) :
    κ.2.length ≤ k ∧ tot κ = 2 * P * n ∧
    P * n ≤ c * ((List.range P).map (fun i =>
      ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum ∧
    3 * ((List.range P).map (fun i =>
      ((List.range n).map (fun j => ind (inArc κ (2 * n * i + j)))).sum)).sum ≤ 2 * (P * n) := by
  obtain ⟨g0, segs, hs, hlen, hw, h1, h2, _⟩ := h
  have hT := arcT_eq _ P n hn1 g0 segs hw
  rw [hs, arcs_cells] at hT
  refine ⟨?_, ?_, by rw [← hT]; exact h1, by rw [← hT]; exact h2⟩
  · rw [← hs]; simp [shapeOf]; exact hlen
  · rw [← hs, ← shape_total _ P n g0 segs hw]
    simp [tot, totF, shapeOf, List.map_map, Function.comp_def]

/-! ### The set `K` -/

private def Kset (n ℓ g i0 : Nat) (δ : Int) (E : List Int) : List Nat :=
  ((List.range ℓ).filter (fun o => decide ((((g * ℓ + o : Nat) : Int) + δ) ∉ E))).map
    (fun o => i0 * n + (g * ℓ + o))

private theorem mem_Kset (n ℓ g i0 : Nat) (δ : Int) (E : List Int) (x : Nat) :
    x ∈ Kset n ℓ g i0 δ E ↔
      ∃ o, o < ℓ ∧ (((g * ℓ + o : Nat) : Int) + δ) ∉ E ∧ x = i0 * n + (g * ℓ + o) := by
  simp only [Kset, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨o, ⟨h1, h2⟩, h3⟩; exact ⟨o, h1, h2, h3.symm⟩
  · rintro ⟨o, h1, h2, h3⟩; exact ⟨o, ⟨h1, h2⟩, h3.symm⟩

private theorem Kset_nodup (n ℓ g i0 : Nat) (δ : Int) (E : List Int) :
    (Kset n ℓ g i0 δ E).Nodup := by
  unfold Kset List.Nodup
  rw [List.pairwise_map]
  exact (List.nodup_range.filter _).imp (fun h e => h (by omega))

private theorem Kset_length (n ℓ g i0 : Nat) (δ : Int) (E : List Int) :
    ℓ ≤ (Kset n ℓ g i0 δ E).length + E.length := by
  have h1 := List.length_eq_countP_add_countP
    (fun o => decide ((((g * ℓ + o : Nat) : Int) + δ) ∉ E)) (l := List.range ℓ)
  have h2 : (List.range ℓ).countP
      (fun o => decide ¬(decide ((((g * ℓ + o : Nat) : Int) + δ) ∉ E)) = true) ≤
      (List.range ℓ).countP (fun o => E.any (fun e => decide (e = ((g * ℓ + o : Nat) : Int) + δ))) := by
    apply List.countP_mono_left
    intro o _ ho
    simp only [decide_eq_true_eq, Decidable.not_not] at ho
    exact List.any_eq_true.mpr ⟨_, ho, by simp⟩
  have h3 := countP_any_le (List.range ℓ) List.nodup_range
    (fun e o => decide (e = ((g * ℓ + o : Nat) : Int) + δ)) (by
      intro e x x' hx hx'; simp only [decide_eq_true_eq] at hx hx'; omega) E
  rw [List.length_range] at h1
  simp only [Kset, List.length_map, ← List.countP_eq_length_filter]
  omega

/-! ### Small facts about vectors -/

private theorem getD_lt (p : Nat) (hp : 0 < p) (v : List Nat) (hv : ∀ x ∈ v, x < p) (i : Nat) :
    v.getD i 0 < p := by
  rw [List.getD_eq_getElem?_getD]
  cases h : v[i]? with
  | none => exact hp
  | some a => exact hv a (List.mem_of_getElem? h)

private theorem getD_of_lt (v : List Nat) (i : Nat) (h : i < v.length) : v.getD i 0 = v[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private theorem bOf_lt (p n P : Nat) (hp : 0 < p) (v : List Nat) (hv : ∀ x ∈ v, x < p)
    (i j : Nat) : bOf p n P v i j < p := by
  unfold bOf
  split
  · exact getD_lt p hp v hv _
  · exact Nat.mod_lt _ hp

/-! ### Injectivity on the mixed block -/

private theorem inj_core (p k c P n ℓ g i0 iS iT : Nat) (κ : Shape) (pc0 : Nat × Nat × Int)
    (hp : 2 ≤ p) (hn1 : 1 ≤ n) (hgn : g * ℓ + ℓ ≤ n) (hi0 : i0 + 1 < P)
    (hpc0 : pc0 ∈ pieces n κ)
    (hST : (iS = i0 ∧ iT = P - 1) ∨ (iS = P - 1 ∧ iT = i0))
    (hin : ∀ o, o < ℓ → pc0.1 ≤ 2 * n * iS + (g * ℓ + o) ∧ 2 * n * iS + (g * ℓ + o) < pc0.2.1)
    (harc : ∀ o, o < ℓ → inArc κ (2 * n * iT + (g * ℓ + o)) = true)
    (v v' : List Nat) (hv : ∀ x ∈ v, x < p) (hv' : ∀ x ∈ v', x < p)
    (hb : Bad p k c P n κ v) (hb' : Bad p k c P n κ v')
    (hag : ∀ x, x ∉ Kset n ℓ g i0 pc0.2.2 (excs n κ) → v.getD x 0 = v'.getD x 0) :
    ∀ x, v.getD x 0 = v'.getD x 0 := by
  have hp0 : 0 < p := by omega
  intro x
  by_cases hx : x ∈ Kset n ℓ g i0 pc0.2.2 (excs n κ)
  case neg => exact hag x hx
  obtain ⟨o, ho, hy, rfl⟩ := (mem_Kset _ _ _ _ _ _ _).mp hx
  have hjn : g * ℓ + o < n := by omega
  have hiS : iS < P := by omega
  -- where the two matrices can differ
  have hD : ∀ i jj, i < P → jj < n → bOf p n P v i jj ≠ bOf p n P v' i jj →
      (i = i0 ∨ i = P - 1) ∧ ∃ o', o' < ℓ ∧ jj = g * ℓ + o' := by
    intro i jj hi hjj hne
    have key : ∀ i', v.getD (i' * n + jj) 0 ≠ v'.getD (i' * n + jj) 0 →
        i' = i0 ∧ ∃ o', o' < ℓ ∧ jj = g * ℓ + o' := by
      intro i' hne'
      have hm : i' * n + jj ∈ Kset n ℓ g i0 pc0.2.2 (excs n κ) :=
        Classical.byContradiction (fun hm => hne' (hag _ hm))
      obtain ⟨o', ho', _, he⟩ := (mem_Kset _ _ _ _ _ _ _).mp hm
      have := divmod_unique n i' jj i0 (g * ℓ + o') hjj (by omega) he
      exact ⟨this.1, o', ho', this.2⟩
    unfold bOf at hne
    by_cases hi1 : i + 1 < P
    · rw [ite_eq_left hi1, ite_eq_left hi1] at hne
      obtain ⟨h1, h2⟩ := key i hne
      exact ⟨Or.inl h1, h2⟩
    · rw [ite_eq_right hi1, ite_eq_right hi1] at hne
      refine ⟨Or.inr (by omega), ?_⟩
      apply Classical.byContradiction
      intro hno
      apply hne
      have : (List.range (P - 1)).map (fun i' => v.getD (i' * n + jj) 0) =
          (List.range (P - 1)).map (fun i' => v'.getD (i' * n + jj) 0) := by
        apply List.map_congr_left
        intro i' _
        exact Classical.byContradiction (fun hne' => hno (key i' hne').2)
      rw [this]
  -- the non-zero terms of the sum over the pieces
  have hG : ∀ pc ∈ pieces n κ,
      colDiff (bOf p n P v) (bOf p n P v') P n pc.1 pc.2.1
        ((((g * ℓ + o : Nat) : Int) + pc0.2.2) - pc.2.2) ≠ 0 →
      ∃ s, pc.1 ≤ s ∧ s < pc.2.1 ∧ pc0.1 ≤ s ∧ s < pc0.2.1 := by
    intro pc hpc hne
    unfold colDiff at hne
    split at hne
    · rename_i hjr
      obtain ⟨i, hi, hti⟩ := exists_of_sum_ne_zero_int _ _ hne
      rw [List.mem_range] at hi
      split at hti
      · rename_i hcond
        have hne2 : bOf p n P v i ((((g * ℓ + o : Nat) : Int) + pc0.2.2) - pc.2.2).toNat ≠
            bOf p n P v' i ((((g * ℓ + o : Nat) : Int) + pc0.2.2) - pc.2.2).toNat := by
          intro e; apply hti; rw [e]; omega
        obtain ⟨hii, o', ho', hjj⟩ := hD i _ hi (by omega) hne2
        rw [hjj] at hcond
        have hiST : i = iS ∨ i = iT := by omega
        rcases hiST with rfl | rfl
        · exact ⟨_, hcond.1, hcond.2, (hin o' ho').1, (hin o' ho').2⟩
        · exact absurd hcond (not_piece_of_arc n κ _ (harc o' ho') pc hpc)
      · exact absurd rfl hti
    · exact absurd rfl hne
  have hsum := sum_one_sorted_int _ (pieces n κ) (pieces_pairwise n κ) pc0 hpc0 hG
  have hG0 : colDiff (bOf p n P v) (bOf p n P v') P n pc0.1 pc0.2.1
      ((((g * ℓ + o : Nat) : Int) + pc0.2.2) - pc0.2.2) =
      (bOf p n P v iS (g * ℓ + o) : Int) - bOf p n P v' iS (g * ℓ + o) := by
    have hyj : (((g * ℓ + o : Nat) : Int) + pc0.2.2) - pc0.2.2 = ((g * ℓ + o : Nat) : Int) := by
      omega
    rw [colDiff, hyj, ite_eq_left (by omega)]
    simp only [Int.toNat_natCast]
    rw [sum_one_nodup_int _ (List.range P) List.nodup_range iS (List.mem_range.mpr hiS)]
    · rw [ite_eq_left (hin o ho)]
    · intro i hi hne
      rw [List.mem_range] at hi
      split
      · rename_i hcond
        apply Classical.byContradiction
        intro hd
        have hne2 : bOf p n P v i (g * ℓ + o) ≠ bOf p n P v' i (g * ℓ + o) := by
          intro e; apply hd; rw [e]; omega
        obtain ⟨hii, o', ho', hjj⟩ := hD i _ hi hjn hne2
        have : i = iT := by omega
        subst this
        exact not_piece_of_arc n κ _ (harc o ho) pc0 hpc0 hcond
      · rfl
  -- the two replaced words lie in the word problem
  obtain ⟨g0, segs, hs, -, hw, -, -, hwp⟩ := hb
  obtain ⟨g0', segs', hs', -, hw', -, -, hwp'⟩ := hb'
  have hdf := diff_formula (bOf p n P v) (bOf p n P v') P n hn1 g0 g0' segs segs' hw hw'
    (hs.trans hs'.symm) ((((g * ℓ + o : Nat) : Int) + pc0.2.2)) (by rw [hs]; exact hy)
  rw [hs] at hdf
  have hdvd := Int.dvd_sub (hwp.2 ((((g * ℓ + o : Nat) : Int) + pc0.2.2)))
    (hwp'.2 ((((g * ℓ + o : Nat) : Int) + pc0.2.2)))
  rw [hdf, hsum, hG0] at hdvd
  have hl1 := bOf_lt p n P hp0 v hv iS (g * ℓ + o)
  have hl2 := bOf_lt p n P hp0 v' hv' iS (g * ℓ + o)
  have heq := eq_of_dvd_sub p _ _ (by omega) (by omega) (by omega) (by omega) hdvd
  have heqN : bOf p n P v iS (g * ℓ + o) = bOf p n P v' iS (g * ℓ + o) := by exact_mod_cast heq
  rcases hST with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · simp only [bOf, ite_eq_left hi0] at heqN
    exact heqN
  · have hnot : ¬(P - 1 + 1 < P) := by omega
    simp only [bOf, ite_eq_right hnot] at heqN
    have hmod := mod_neg_inj p _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) heqN
    generalize hS : ((List.range (P - 1)).map (fun i' => v.getD (i' * n + (g * ℓ + o)) 0)).sum = S
      at hmod
    generalize hS' : ((List.range (P - 1)).map (fun i' => v'.getD (i' * n + (g * ℓ + o)) 0)).sum = S'
      at hmod
    have hsplit : (S : Int) - S' = (v.getD (i0 * n + (g * ℓ + o)) 0 : Int) -
        v'.getD (i0 * n + (g * ℓ + o)) 0 := by
      rw [← hS, ← hS', cast_sum_int, cast_sum_int, ← sum_sub_int]
      apply sum_one_nodup_int _ _ List.nodup_range i0 (List.mem_range.mpr (by omega))
      intro i' _ hne
      have : v.getD (i' * n + (g * ℓ + o)) 0 = v'.getD (i' * n + (g * ℓ + o)) 0 := by
        apply hag
        intro hm
        obtain ⟨o', ho', _, he⟩ := (mem_Kset _ _ _ _ _ _ _).mp hm
        exact hne (divmod_unique n i' _ i0 _ hjn (by omega) he).1
      show ((v.getD (i' * n + (g * ℓ + o)) 0 : Nat) : Int) - ((v'.getD (i' * n + (g * ℓ + o)) 0 : Nat) : Int) = 0
      rw [this]; omega
    have hdvd2 : (p : Int) ∣ (S : Int) - S' := by
      have e1 := Nat.div_add_mod S p
      have e2 := Nat.div_add_mod S' p
      refine ⟨(S / p : Nat) - (S' / p : Nat), ?_⟩
      rw [Int.mul_sub]
      have f1 : ((p * (S / p) + S % p : Nat) : Int) = S := by rw [e1]
      have f2 : ((p * (S' / p) + S' % p : Nat) : Int) = S' := by rw [e2]
      rw [hmod] at f1
      simp only [Int.natCast_add, Int.natCast_mul] at f1 f2
      omega
    rw [hsplit] at hdvd2
    have := eq_of_dvd_sub p _ _ (by omega) (by omega)
      (by have := getD_lt p hp0 v hv (i0 * n + (g * ℓ + o)); omega)
      (by have := getD_lt p hp0 v' hv' (i0 * n + (g * ℓ + o)); omega) hdvd2
    exact_mod_cast this


/-- For every shape `κ` there is a set `K` of at least `ℓ - (2k+2)` coordinates such that
    two vectors that are bad for `κ` and agree outside `K` are equal. -/
theorem bad_inj (p k c ℓ P B n M : Nat) (hp : 2 ≤ p) (hk : 1 ≤ k) (_hc : 1 ≤ c) (hℓ : 1 ≤ ℓ)
    (hP : P = 2 * k + 1) (hB : B = 2 * k * c + 6 * k + 1) (hn : n = B * ℓ)
    (hM : M = 2 * k * n) (κ : Shape) :
    ∃ K : List Nat, K.Nodup ∧ (∀ x ∈ K, x < M) ∧ ℓ ≤ K.length + (2 * k + 2) ∧
      ∀ v v' : List Nat, v.length = M → v'.length = M →
        (∀ x ∈ v, x < p) → (∀ x ∈ v', x < p) →
        Bad p k c P n κ v → Bad p k c P n κ v' →
        (∀ i, i ∉ K → v.getD i 0 = v'.getD i 0) → v = v' := by
  have hℓn : ℓ ≤ n := by
    rw [hn]; have := Nat.mul_le_mul_right ℓ (show 1 ≤ B by omega); rw [Nat.one_mul] at this
    exact this
  have hn1 : 1 ≤ n := by omega
  have hnM : n ≤ M := by
    rw [hM]; have := Nat.mul_le_mul_right n (show 1 ≤ 2 * k by omega); rw [Nat.one_mul] at this
    exact this
  by_cases hex : ∃ v, Bad p k c P n κ v
  case neg =>
    refine ⟨List.range ℓ, List.nodup_range, ?_, ?_, ?_⟩
    · intro x hx; rw [List.mem_range] at hx; omega
    · rw [List.length_range]; omega
    · intro v v' _ _ _ _ hb; exact absurd ⟨v, hb⟩ hex
  obtain ⟨v0, hb0⟩ := hex
  obtain ⟨hlen, htot, h1, h2⟩ := bad_facts p k c P n κ v0 hn1 hb0
  obtain ⟨g, hg, hcl, i1, hi1, i2, hi2, ht1, ht2⟩ :=
    mixed_block k c ℓ P B n κ hk hℓ hP hB hn hlen h1 h2
  have hgn : g * ℓ + ℓ ≤ n := by
    rw [hn, ← Nat.succ_mul]; exact Nat.mul_le_mul_right ℓ hg
  have hpass : ∀ i, i < P → 2 * n * i + n ≤ tot κ := by
    intro i hi
    rw [htot]
    have := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ P by omega)
    rw [Nat.mul_succ] at this
    have e : 2 * n * P = 2 * P * n := Nat.mul_right_comm 2 n P
    omega
  have hu := uniform κ n ℓ g hcl hgn
  -- the final step, for either kind of mixed block
  have final : ∀ i0 iS iT (pc0 : Nat × Nat × Int), i0 + 1 < P → pc0 ∈ pieces n κ →
      ((iS = i0 ∧ iT = P - 1) ∨ (iS = P - 1 ∧ iT = i0)) →
      (∀ o, o < ℓ → pc0.1 ≤ 2 * n * iS + (g * ℓ + o) ∧ 2 * n * iS + (g * ℓ + o) < pc0.2.1) →
      (∀ o, o < ℓ → inArc κ (2 * n * iT + (g * ℓ + o)) = true) →
      ∃ K : List Nat, K.Nodup ∧ (∀ x ∈ K, x < M) ∧ ℓ ≤ K.length + (2 * k + 2) ∧
        ∀ v v' : List Nat, v.length = M → v'.length = M →
          (∀ x ∈ v, x < p) → (∀ x ∈ v', x < p) →
          Bad p k c P n κ v → Bad p k c P n κ v' →
          (∀ i, i ∉ K → v.getD i 0 = v'.getD i 0) → v = v' := by
    intro i0 iS iT pc0 hi0 hpc0 hST hin harc
    refine ⟨Kset n ℓ g i0 pc0.2.2 (excs n κ), Kset_nodup _ _ _ _ _ _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨o, ho, _, rfl⟩ := (mem_Kset _ _ _ _ _ _ _).mp hx
      have := Nat.mul_le_mul_right n (show i0 + 1 ≤ 2 * k by omega)
      rw [Nat.succ_mul] at this
      rw [hM]; omega
    · have := Kset_length n ℓ g i0 pc0.2.2 (excs n κ)
      rw [excs_length] at this
      omega
    · intro v v' hl hl' hv hv' hb hb' hag
      have hall := inj_core p k c P n ℓ g i0 iS iT κ pc0 hp hn1 hgn hi0 hpc0 hST hin harc
        v v' hv hv' hb hb' hag
      apply List.ext_getElem (by omega)
      intro i h1 h2
      rw [← getD_of_lt v i h1, ← getD_of_lt v' i h2]
      exact hall i
  cases hlast : inArc κ (2 * n * (P - 1) + g * ℓ)
  · -- the last pass is in a context piece
    obtain ⟨pcL, hpcL, hinL⟩ := cover n κ _ (by have := hpass (P - 1) (by omega); omega) hlast
    have hinL' := piece_uniform n ℓ g κ hcl hgn (P - 1) (hpass (P - 1) (by omega)) pcL hpcL hinL
    have hne : i1 ≠ P - 1 := by
      intro e; rw [e, hlast] at ht1; exact Bool.noConfusion ht1
    exact final i1 (P - 1) i1 pcL (by omega) hpcL (Or.inr ⟨rfl, rfl⟩) hinL'
      (fun o ho => by rw [hu i1 o ho]; exact ht1)
  · -- the last pass is in an arc
    obtain ⟨pc2, hpc2, hin2⟩ := cover n κ _ (by have := hpass i2 hi2; omega) ht2
    have hin2' := piece_uniform n ℓ g κ hcl hgn i2 (hpass i2 hi2) pc2 hpc2 hin2
    have hne : i2 ≠ P - 1 := by
      intro e; rw [e, hlast] at ht2; exact Bool.noConfusion ht2
    exact final i2 i2 (P - 1) pc2 (by omega) hpc2 (Or.inl ⟨rfl, rfl⟩) hin2'
      (fun o ho => by rw [hu (P - 1) o ho]; exact hlast)

end MCFGroups.Lamp
