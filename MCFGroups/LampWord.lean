/-
  The witness words of the lamplighter theorem: their skeleton, their lamps, and the lamps
  of a factorisation in which the arcs are replaced.
-/
import MCFGroups.LampDefs

namespace MCFGroups.Lamp

/-! ### Auxiliary lemmas -/

theorem lw_disp_append (u v : List LSym) : disp (u ++ v) = disp u + disp v := by
  induction u with
  | nil => simp [disp]
  | cons x u ih => cases x <;> simp only [List.cons_append, disp, ih] <;> omega

theorem lw_lamp_append (u v : List LSym) (z y : Int) :
    lampFrom (u ++ v) z y = lampFrom u z y + lampFrom v (z + disp u) y := by
  induction u generalizing z with
  | nil => simp [lampFrom, disp]
  | cons x u ih =>
    cases x
    · simp only [List.cons_append, lampFrom, disp, ih, Int.add_assoc]
    · simp only [List.cons_append, lampFrom, disp, ih, Int.add_assoc]
    · simp only [List.cons_append, lampFrom, disp, ih]
      rw [show z + 1 + disp u = z + (disp u + 1) by omega]
    · simp only [List.cons_append, lampFrom, disp, ih]
      rw [show z - 1 + disp u = z + (disp u - 1) by omega]

theorem lw_lamp_shift (w : List LSym) (z d y : Int) :
    lampFrom w (z + d) y = lampFrom w z (y - d) := by
  induction w generalizing z with
  | nil => simp [lampFrom]
  | cons x w ih =>
    cases x
    · simp only [lampFrom, ih]
      have : (z + d = y) ↔ (z = y - d) := by omega
      simp only [this]
    · simp only [lampFrom, ih]
      have : (z + d = y) ↔ (z = y - d) := by omega
      simp only [this]
    · simp only [lampFrom]
      rw [show z + d + 1 = (z + 1) + d by omega, ih]
    · simp only [lampFrom]
      rw [show z + d - 1 = (z - 1) + d by omega, ih]

theorem lw_sk_append (u v : List LSym) : sk (u ++ v) = sk u + sk v := by
  simp only [sk, List.count_append]; omega

theorem lw_sum_range_succ_int (f : Nat → Int) (P : Nat) :
    ((List.range (P + 1)).map f).sum = ((List.range P).map f).sum + f P := by
  simp [List.range_succ, List.sum_append]

theorem lw_sum_range_succ_nat (f : Nat → Nat) (P : Nat) :
    ((List.range (P + 1)).map f).sum = ((List.range P).map f).sum + f P := by
  simp [List.range_succ, List.sum_append]

theorem lw_sum_map_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem lw_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem lw_sum_const (P n : Nat) : ((List.range P).map (fun _ => n)).sum = P * n := by
  induction P with
  | zero => simp
  | succ P ih => rw [lw_sum_range_succ_nat, ih, Nat.succ_mul]

theorem lw_countP_lt (c s : Nat) : ∀ n : Nat,
    (List.range n).countP (fun j => decide (c + j < s)) = min (s - c) n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h : c + n < s <;> simp [h] <;> omega

theorem lw_countP_split (st en : Nat) (h : st ≤ en) (f : Nat → Nat) : ∀ l : List Nat,
    l.countP (fun j => decide (f j < en)) =
      l.countP (fun j => decide (f j < st)) + l.countP (fun j => decide (st ≤ f j ∧ f j < en)) := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    (repeat' split) <;> omega

theorem lw_prefix_append {α : Type} {l X Y : List α} (h : l <+: X ++ Y) :
    l <+: X ∨ ∃ l', l = X ++ l' ∧ l' <+: Y := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨as, h1, _⟩ | ⟨bs, h1, h2⟩
  · exact Or.inl ⟨as, h1.symm⟩
  · exact Or.inr ⟨bs, h1, ⟨t, h2.symm⟩⟩

/-! ### dS -/

theorem lw_dS_le {n s : Nat} (h : s ≤ n) : dS n s = (s : Int) := by
  unfold dS
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : s = 0 := by omega
    subst this; simp
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]

theorem lw_dS_ge {n s : Nat} (h1 : n ≤ s) (h2 : s ≤ 2 * n) :
    dS n s = ((2 * n - s : Nat) : Int) := by
  unfold dS
  rcases Nat.lt_or_ge s (2 * n) with h | h
  · rw [Nat.mod_eq_of_lt h]; split <;> omega
  · have : s = 2 * n := by omega
    subst this; rw [Nat.mod_self]; simp

theorem lw_dS_add (n P s : Nat) : dS n (2 * n * P + s) = dS n s := by
  unfold dS
  rw [show 2 * n * P + s = s + 2 * n * P by omega, Nat.add_mul_mod_self_left]

theorem lw_dS_zero (n : Nat) : dS n 0 = 0 := by
  rw [lw_dS_le (Nat.zero_le n)]; rfl

/-! ### Replicates, cells and passes -/

theorem lw_rep_a (m : Nat) (z y : Int) :
    disp (List.replicate m LSym.a) = 0 ∧
    lampFrom (List.replicate m LSym.a) z y = (if z = y then (m : Int) else 0) ∧
    sk (List.replicate m LSym.a) = 0 ∧ (List.replicate m LSym.a).count LSym.t = 0 := by
  induction m with
  | zero => simp [disp, lampFrom, sk]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [List.replicate_succ, disp, lampFrom, h1, h2]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · by_cases h : z = y <;> simp [h]; omega
    · simp only [sk, List.count_cons] at h3 ⊢; simp at h3 ⊢; omega
    · simp only [List.count_cons] at h4 ⊢; simp at h4 ⊢; omega

theorem lw_rep_T (m : Nat) (z y : Int) :
    disp (List.replicate m LSym.T) = -(m : Int) ∧
    lampFrom (List.replicate m LSym.T) z y = 0 ∧
    sk (List.replicate m LSym.T) = m ∧ (List.replicate m LSym.T).count LSym.t = 0 := by
  induction m generalizing z with
  | zero => simp [disp, lampFrom, sk]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (z - 1)
    simp only [List.replicate_succ, disp, lampFrom, h1, h2]
    refine ⟨by simp; omega, by simp, ?_, ?_⟩
    · simp only [sk, List.count_cons] at h3 ⊢; simp at h3 ⊢; omega
    · simp only [List.count_cons] at h4 ⊢; simp at h4 ⊢; omega

theorem lw_cell (b : Nat → Nat → Nat) (i j : Nat) (z y : Int) :
    disp (cell b i j) = 1 ∧ lampFrom (cell b i j) z y = (if z = y then (b i j : Int) else 0) ∧
    sk (cell b i j) = 1 ∧ (cell b i j).count LSym.t = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := lw_rep_a (b i j) z y
  unfold cell
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lw_disp_append, h1]; simp [disp]
  · rw [lw_lamp_append, h2]; simp [lampFrom]
  · rw [lw_sk_append, h3]; simp [sk]
  · rw [List.count_append, h4]; simp

theorem lw_passX_succ (b : Nat → Nat → Nat) (k i : Nat) :
    passX b (k + 1) i = passX b k i ++ cell b i k := by
  unfold passX
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem lw_passX (b : Nat → Nat → Nat) (i : Nat) : ∀ k : Nat,
    disp (passX b k i) = k ∧ sk (passX b k i) = k ∧ (passX b k i).count LSym.t = k ∧
    ∀ y : Int, lampFrom (passX b k i) 0 y = if 0 ≤ y ∧ y < k then (b i y.toNat : Int) else 0 := by
  intro k
  induction k with
  | zero => simp [passX, disp, sk, lampFrom]; intros; omega
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [lw_passX_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lw_disp_append, h1, (lw_cell b i k 0 0).1]; omega
    · rw [lw_sk_append, h2, (lw_cell b i k 0 0).2.2.1]
    · rw [List.count_append, h3, (lw_cell b i k 0 0).2.2.2]
    · intro y
      rw [lw_lamp_append, h4, h1, (lw_cell b i k _ y).2.1]
      by_cases hy : y = (k : Int)
      · subst hy; simp; intro h; omega
      · have e1 : ¬ ((0 : Int) + k = y) := by omega
        have e2 : (0 ≤ y ∧ y < ((k + 1 : Nat) : Int)) ↔ (0 ≤ y ∧ y < k) := by omega
        simp only [e1, e2, ↓reduceIte, Int.add_zero]

theorem lw_pass (b : Nat → Nat → Nat) (n i : Nat) :
    disp (pass b n i) = 0 ∧ sk (pass b n i) = 2 * n ∧ (pass b n i).count LSym.t = n ∧
    ∀ y : Int, lampFrom (pass b n i) 0 y = if 0 ≤ y ∧ y < n then (b i y.toNat : Int) else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := lw_passX b i n
  unfold pass
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lw_disp_append, h1, (lw_rep_T n 0 0).1]; omega
  · rw [lw_sk_append, h2, (lw_rep_T n 0 0).2.2.1]; omega
  · simp [List.count_append, h3, (lw_rep_T n 0 0).2.2.2]
  · intro y
    rw [lw_lamp_append, h4, (lw_rep_T n _ y).2.1, Int.add_zero]

theorem lw_wb_succ (b : Nat → Nat → Nat) (P n : Nat) :
    wb b (P + 1) n = wb b P n ++ pass b n P := by
  unfold wb
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem lw_wb (b : Nat → Nat → Nat) (n : Nat) : ∀ P : Nat,
    disp (wb b P n) = 0 ∧ sk (wb b P n) = 2 * P * n ∧ (wb b P n).count LSym.t = P * n ∧
    ∀ y : Int, lampFrom (wb b P n) 0 y =
      if 0 ≤ y ∧ y < n then ((List.range P).map (fun i => (b i y.toNat : Int))).sum else 0 := by
  intro P
  induction P with
  | zero => simp [wb, disp, sk, lampFrom]
  | succ P ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := lw_pass b n P
    rw [lw_wb_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lw_disp_append, h1, g1]; rfl
    · rw [lw_sk_append, h2, g2, Nat.mul_succ, Nat.add_mul]
    · rw [List.count_append, h3, g3, Nat.succ_mul]
    · intro y
      rw [lw_lamp_append, h4, h1, Int.add_zero, g4, lw_sum_range_succ_int]
      by_cases hc : 0 ≤ y ∧ y < n
      · simp [hc]
      · simp [hc]


/-! ### Prefixes -/

theorem lw_passX_prefix (b : Nat → Nat → Nat) (i : Nat) : ∀ (k : Nat) (ρ : List LSym),
    ρ <+: passX b k i →
    ∃ j0 m, ((j0 < k ∧ m ≤ b i j0) ∨ (j0 = k ∧ m = 0)) ∧
      ρ = passX b j0 i ++ List.replicate m LSym.a := by
  intro k
  induction k with
  | zero =>
    intro ρ h
    have : ρ = [] := by simpa [passX] using h
    exact ⟨0, 0, Or.inr ⟨rfl, rfl⟩, by simp [this, passX]⟩
  | succ k ih =>
    intro ρ h
    rw [lw_passX_succ] at h
    rcases lw_prefix_append h with h1 | ⟨σ, rfl, h2⟩
    · obtain ⟨j0, m, hc, he⟩ := ih ρ h1
      refine ⟨j0, m, ?_, he⟩
      rcases hc with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨by omega, a2⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · unfold cell at h2
      rcases lw_prefix_append h2 with h3 | ⟨τ, rfl, h4⟩
      · obtain ⟨hl, he⟩ := List.prefix_replicate_iff.mp h3
        exact ⟨k, σ.length, Or.inl ⟨by omega, hl⟩, congrArg (passX b k i ++ ·) he⟩
      · rcases List.prefix_cons_iff.mp h4 with h5 | ⟨τ', h5, h6⟩
        · subst h5
          exact ⟨k, b i k, Or.inl ⟨by omega, Nat.le_refl _⟩, by simp⟩
        · have : τ' = [] := List.prefix_nil.mp h6
          subst this; subst h5
          refine ⟨k + 1, 0, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rw [lw_passX_succ]; simp [cell]

theorem lw_pass_prefix (b : Nat → Nat → Nat) (n i : Nat) (ρ : List LSym) (h : ρ <+: pass b n i) :
    (∃ j0 m, j0 < n ∧ m ≤ b i j0 ∧ ρ = passX b j0 i ++ List.replicate m LSym.a) ∨
    (∃ m, m ≤ n ∧ ρ = passX b n i ++ List.replicate m LSym.T) := by
  unfold pass at h
  rcases lw_prefix_append h with h1 | ⟨σ, rfl, h2⟩
  · obtain ⟨j0, m, hc, he⟩ := lw_passX_prefix b i n ρ h1
    rcases hc with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨j0, m, a1, a2, he⟩
    · subst a1 a2; exact Or.inr ⟨0, Nat.zero_le _, by simpa using he⟩
  · obtain ⟨hl, he⟩ := List.prefix_replicate_iff.mp h2
    exact Or.inr ⟨σ.length, hl, congrArg _ he⟩

theorem lw_pass_pre_facts (b : Nat → Nat → Nat) (n i : Nat) (ρ : List LSym)
    (h : ρ <+: pass b n i) :
    sk ρ ≤ 2 * n ∧ disp ρ = dS n (sk ρ) ∧
    (∀ j : Nat, j < n → j ≠ sk ρ → lampFrom ρ 0 (j : Int) = if j < sk ρ then (b i j : Int) else 0) ∧
    (∀ y : Int, (y < 0 ∨ (n : Int) ≤ y) → lampFrom ρ 0 y = 0) ∧
    ρ.count LSym.t = min (sk ρ) n := by
  rcases lw_pass_prefix b n i ρ h with ⟨j0, m, hj, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨p1, p2, p3, p4⟩ := lw_passX b i j0
    have q := lw_rep_a m
    have hsk : sk (passX b j0 i ++ List.replicate m LSym.a) = j0 := by
      rw [lw_sk_append, p2, (q 0 0).2.2.1, Nat.add_zero]
    have hl : ∀ y : Int, lampFrom (passX b j0 i ++ List.replicate m LSym.a) 0 y =
        (if 0 ≤ y ∧ y < j0 then (b i y.toNat : Int) else 0) +
          (if (j0 : Int) = y then (m : Int) else 0) := by
      intro y; rw [lw_lamp_append, p4, p1, Int.zero_add, (q _ y).2.1]
    rw [hsk]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [lw_disp_append, p1, (q 0 0).1, lw_dS_le (n := n) (s := j0) (by omega)]; simp
    · intro j _ hne
      rw [hl]
      have e1 : ¬ ((j0 : Int) = j) := by omega
      by_cases hlt : j < j0
      · have e2 : (0 ≤ (j:Int) ∧ (j:Int) < j0) := by omega
        simp [e1, e2, hlt]
      · simp [e1, hlt]
    · intro y hy
      rw [hl]
      have e1 : ¬ ((j0 : Int) = y) := by omega
      have e2 : ¬ (0 ≤ y ∧ y < j0) := by omega
      simp [e1, e2]
    · rw [List.count_append, p3, (q 0 0).2.2.2]; omega
  · obtain ⟨p1, p2, p3, p4⟩ := lw_passX b i n
    have q := lw_rep_T m
    have hsk : sk (passX b n i ++ List.replicate m LSym.T) = n + m := by
      rw [lw_sk_append, p2, (q 0 0).2.2.1]
    have hl : ∀ y : Int, lampFrom (passX b n i ++ List.replicate m LSym.T) 0 y =
        (if 0 ≤ y ∧ y < n then (b i y.toNat : Int) else 0) := by
      intro y; rw [lw_lamp_append, p4, (q _ y).2.1, Int.add_zero]
    rw [hsk]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [lw_disp_append, p1, (q 0 0).1, lw_dS_ge (n := n) (s := n + m) (by omega) (by omega)]
      omega
    · intro j hj _
      rw [hl]
      have e2 : (0 ≤ (j:Int) ∧ (j:Int) < n) := by omega
      have e3 : j < n + m := by omega
      simp [e2, e3]
    · intro y hy
      rw [hl]
      have e2 : ¬ (0 ≤ y ∧ y < n) := by omega
      simp [e2]
    · rw [List.count_append, p3, (q 0 0).2.2.2]; omega

/-- **The prefix lemma.** -/
theorem lw_prefix (b : Nat → Nat → Nat) (n : Nat) : ∀ (P : Nat) (π : List LSym),
    π <+: wb b P n →
    sk π ≤ 2 * P * n ∧ disp π = dS n (sk π) ∧
    (∀ j : Nat, j < n → sk π % (2 * n) ≠ j →
      lampFrom π 0 (j : Int) =
        ((List.range P).map (fun i => if 2 * n * i + j < sk π then (b i j : Int) else 0)).sum) ∧
    (∀ y : Int, (y < 0 ∨ (n : Int) ≤ y) → lampFrom π 0 y = 0) ∧
    π.count LSym.t =
      ((List.range P).map (fun i =>
        (List.range n).countP (fun j => decide (2 * n * i + j < sk π)))).sum := by
  intro P
  induction P with
  | zero =>
    intro π h
    have : π = [] := by simpa [wb] using h
    subst this
    simp [sk, disp, lampFrom, lw_dS_zero]
  | succ P ih =>
    intro π h
    rw [lw_wb_succ] at h
    obtain ⟨w1, w2, w3, w4⟩ := lw_wb b n P
    have eP : 2 * P * n = 2 * n * P := Nat.mul_right_comm 2 P n
    have eP1 : 2 * (P + 1) * n = 2 * n * P + 2 * n := by
      rw [Nat.mul_right_comm, Nat.mul_succ]
    rcases lw_prefix_append h with h1 | ⟨ρ, rfl, h2⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := ih π h1
      refine ⟨by omega, a2, ?_, a4, ?_⟩
      · intro j hj hne
        rw [a3 j hj hne, lw_sum_range_succ_int]
        have : ¬ (2 * n * P + j < sk π) := by omega
        simp [this]
      · rw [a5, lw_sum_range_succ_nat]
        simp only [lw_countP_lt]
        omega
    · obtain ⟨r1, r2, r3, r4, r5⟩ := lw_pass_pre_facts b n P ρ h2
      have hsk : sk (wb b P n ++ ρ) = 2 * n * P + sk ρ := by rw [lw_sk_append, w2, eP]
      have hl : ∀ y, lampFrom (wb b P n ++ ρ) 0 y = lampFrom (wb b P n) 0 y + lampFrom ρ 0 y := by
        intro y; rw [lw_lamp_append, w1, Int.zero_add]
      rw [hsk]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [lw_disp_append, w1, r2, lw_dS_add, Int.zero_add]
      · intro j hj hne
        have hne' : j ≠ sk ρ := by
          rw [show 2 * n * P + sk ρ = sk ρ + 2 * n * P by omega, Nat.add_mul_mod_self_left] at hne
          intro he
          rw [← he, Nat.mod_eq_of_lt (by omega)] at hne
          exact hne rfl
        rw [hl, w4, r3 j hj hne', lw_sum_range_succ_int]
        have e : (0 ≤ (j:Int) ∧ (j:Int) < n) := by omega
        have e2 : (2 * n * P + j < 2 * n * P + sk ρ) ↔ j < sk ρ := by omega
        have hsum : (List.range P).map
            (fun i => if 2 * n * i + j < 2 * n * P + sk ρ then (b i j : Int) else 0) =
            (List.range P).map (fun i => (b i j : Int)) := by
          apply List.map_congr_left
          intro i hi
          have hi' : i < P := List.mem_range.mp hi
          have hm := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ P by omega)
          rw [Nat.mul_succ] at hm
          have : 2 * n * i + j < 2 * n * P + sk ρ := by omega
          simp [this]
        rw [hsum]
        simp only [e, e2, and_self, ↓reduceIte, Int.toNat_natCast]
      · intro y hy
        rw [hl, w4, r4 y hy]
        have : ¬ (0 ≤ y ∧ y < n) := by omega
        simp [this]
      · rw [List.count_append, w3, r5, lw_sum_range_succ_nat]
        simp only [lw_countP_lt]
        have hsum : (List.range P).map (fun i => min (2 * n * P + sk ρ - 2 * n * i) n) =
            (List.range P).map (fun _ => n) := by
          apply List.map_congr_left
          intro i hi
          have hi' : i < P := List.mem_range.mp hi
          have hm := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ P by omega)
          rw [Nat.mul_succ] at hm
          omega
        rw [hsum, lw_sum_const]
        omega

/-- The skeleton of the witness word has length `2 * P * n`. -/
theorem sk_wb (b : Nat → Nat → Nat) (P n : Nat) : sk (wb b P n) = 2 * P * n :=
  (lw_wb b n P).2.1

/-- The witness word has `P * n` letters `t`. -/
theorem count_t_wb (b : Nat → Nat → Nat) (P n : Nat) :
    (wb b P n).count LSym.t = P * n :=
  (lw_wb b n P).2.2.1

/-- If every column sum of `b` is divisible by `p`, the witness word lies in the word
    problem. -/
theorem wb_wp (p : Nat) (b : Nat → Nat → Nat) (P n : Nat)
    (h : ∀ j, j < n → (p : Int) ∣ ((List.range P).map (fun i => (b i j : Int))).sum) :
    LampWP p (wb b P n) := by
  obtain ⟨w1, _, _, w4⟩ := lw_wb b n P
  refine ⟨w1, fun y => ?_⟩
  rw [w4]
  by_cases hc : 0 ≤ y ∧ y < n
  · simp only [hc, and_self, ↓reduceIte]; exact h y.toNat (by omega)
  · simp [hc]

/-! ### Factorisations -/

theorem lw_sk_flatMap (segs : List Seg) (f : Seg → List LSym) :
    sk (segs.flatMap f) = (segs.map (fun s => sk (f s))).sum := by
  induction segs with
  | nil => simp [sk]
  | cons x xs ih => rw [List.flatMap_cons, lw_sk_append, ih]; simp

theorem lw_cnt_split (P n st en : Nat) (h : st ≤ en) :
    ((List.range P).map (fun i =>
        (List.range n).countP (fun j => decide (2 * n * i + j < en)))).sum =
      ((List.range P).map (fun i =>
        (List.range n).countP (fun j => decide (2 * n * i + j < st)))).sum + cellsIn P n st en := by
  unfold cellsIn
  rw [← lw_sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  exact lw_countP_split st en h (fun j => 2 * n * i + j) _

theorem lw_arcT_gen (b : Nat → Nat → Nat) (P n : Nat) : ∀ (segs : List Seg) (π : List LSym),
    π ++ segs.flatMap (fun s => s.u ++ s.g) = wb b P n →
    arcT segs = ((arcsFrom (sk π) (segs.map (fun s => (sk s.u, s.r, sk s.g)))).map
      (fun ar => cellsIn P n ar.1 ar.2)).sum := by
  intro segs
  induction segs with
  | nil => intro π _; simp [arcT, arcsFrom]
  | cons x xs ih =>
    intro π h
    have h1 : π ++ x.u <+: wb b P n :=
      ⟨x.g ++ xs.flatMap (fun s => s.u ++ s.g), by rw [← h]; simp⟩
    have h0 : π <+: wb b P n := ⟨_, h⟩
    have hrest : (π ++ x.u ++ x.g) ++ xs.flatMap (fun s => s.u ++ s.g) = wb b P n := by
      rw [← h]; simp
    have ih' := ih _ hrest
    rw [lw_sk_append, lw_sk_append] at ih'
    have c0 := (lw_prefix b n P π h0).2.2.2.2
    have c1 := (lw_prefix b n P _ h1).2.2.2.2
    rw [List.count_append, lw_sk_append] at c1
    have key : x.u.count LSym.t = cellsIn P n (sk π) (sk π + sk x.u) := by
      have := lw_cnt_split P n (sk π) (sk π + sk x.u) (by omega)
      omega
    simp only [arcT, List.map_cons, List.sum_cons, arcsFrom] at ih' ⊢
    rw [key, ih']

theorem lw_sum4 (l : List Nat) (A B C D E : Nat → Int) (h : ∀ i, E i = (A i - B i) - (C i - D i)) :
    ((l.map A).sum - (l.map B).sum) - ((l.map C).sum - (l.map D).sum) = (l.map E).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, h x]; omega

theorem lw_piece (b b' : Nat → Nat → Nat) (P n : Nat) (π π' g g' : List LSym)
    (hπ : π ++ g <+: wb b P n) (hπ' : π' ++ g' <+: wb b' P n)
    (hs : sk π = sk π') (hg : sk g = sk g') (δ y : Int)
    (h1 : y - δ ≠ (((sk π) % (2 * n) : Nat) : Int))
    (h2 : y - δ ≠ (((sk π + sk g) % (2 * n) : Nat) : Int)) :
    lampFrom g (dS n (sk π) + δ) y - lampFrom g' (dS n (sk π) + δ) y =
      colDiff b b' P n (sk π) (sk π + sk g) (y - δ) := by
  have p0 : π <+: wb b P n := (List.prefix_append π g).trans hπ
  have p0' : π' <+: wb b' P n := (List.prefix_append π' g').trans hπ'
  obtain ⟨_, a2, a3, a4, _⟩ := lw_prefix b n P π p0
  obtain ⟨_, a2', a3', a4', _⟩ := lw_prefix b' n P π' p0'
  obtain ⟨_, _, c3, c4, _⟩ := lw_prefix b n P _ hπ
  obtain ⟨_, _, c3', c4', _⟩ := lw_prefix b' n P _ hπ'
  rw [lw_sk_append] at c3 c3'
  have e1 : ∀ x, lampFrom g (dS n (sk π)) x = lampFrom (π ++ g) 0 x - lampFrom π 0 x := by
    intro x; rw [lw_lamp_append, Int.zero_add, a2]; omega
  have e1' : ∀ x, lampFrom g' (dS n (sk π)) x = lampFrom (π' ++ g') 0 x - lampFrom π' 0 x := by
    intro x; rw [lw_lamp_append, Int.zero_add, a2', ← hs]; omega
  rw [lw_lamp_shift, lw_lamp_shift, e1, e1']
  unfold colDiff
  by_cases hx : 0 ≤ y - δ ∧ y - δ < n
  · obtain ⟨j, hj⟩ : ∃ j : Nat, y - δ = j := ⟨(y - δ).toNat, by omega⟩
    have hjn : j < n := by omega
    rw [hj] at h1 h2 ⊢
    have m1 : sk π % (2 * n) ≠ j := by intro h; apply h1; rw [h]
    have m2 : (sk π + sk g) % (2 * n) ≠ j := by intro h; apply h2; rw [h]
    have m1' : sk π' % (2 * n) ≠ j := by rw [← hs]; exact m1
    have m2' : (sk π' + sk g') % (2 * n) ≠ j := by rw [← hs, ← hg]; exact m2
    rw [c3 j hjn m2, a3 j hjn m1, c3' j hjn m2', a3' j hjn m1']
    have hx2 : 0 ≤ (j : Int) ∧ (j : Int) < n := by omega
    simp only [hx2, and_self, ↓reduceIte, Int.toNat_natCast]
    rw [← hs, ← hg]
    apply lw_sum4
    intro i
    (repeat' split) <;> omega
  · have hx' : y - δ < 0 ∨ (n : Int) ≤ y - δ := by omega
    rw [a4 _ hx', a4' _ hx', c4 _ hx', c4' _ hx']
    simp only [hx, ↓reduceIte]
    omega

theorem lw_diff_gen (b b' : Nat → Nat → Nat) (P n : Nat) (y : Int) : ∀ (segs segs' : List Seg)
    (π π' : List LSym) (δ : Int),
    π ++ segs.flatMap (fun s => s.u ++ s.g) = wb b P n →
    π' ++ segs'.flatMap (fun s => s.u ++ s.g) = wb b' P n →
    sk π = sk π' →
    segs.map (fun s => (sk s.u, s.r, sk s.g)) = segs'.map (fun s => (sk s.u, s.r, sk s.g)) →
    y ∉ (piecesFrom n (sk π) δ (segs.map (fun s => (sk s.u, s.r, sk s.g)))).flatMap (fun pc =>
      [((pc.1 % (2 * n) : Nat) : Int) + pc.2.2, ((pc.2.1 % (2 * n) : Nat) : Int) + pc.2.2]) →
    lampFrom (segs.flatMap (fun s => s.r ++ s.g)) (dS n (sk π) + δ) y -
      lampFrom (segs'.flatMap (fun s => s.r ++ s.g)) (dS n (sk π) + δ) y =
    ((piecesFrom n (sk π) δ (segs.map (fun s => (sk s.u, s.r, sk s.g)))).map
      (fun pc => colDiff b b' P n pc.1 pc.2.1 (y - pc.2.2))).sum := by
  intro segs
  induction segs with
  | nil =>
    intro segs' π π' δ _ _ _ hm _
    cases segs' with
    | nil => simp [lampFrom, piecesFrom]
    | cons x' xs' => simp at hm
  | cons x xs ih =>
    intro segs' π π' δ h h' hs hm hy
    cases segs' with
    | nil => simp at hm
    | cons x' xs' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
      obtain ⟨⟨ha, hr, hc⟩, hm⟩ := hm
      simp only [List.map_cons, piecesFrom, List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hy
      obtain ⟨⟨hy1, hy2⟩, hy⟩ := hy
      have hu : π ++ x.u ++ x.g <+: wb b P n :=
        ⟨xs.flatMap (fun s => s.u ++ s.g), by rw [← h]; simp⟩
      have hu' : π' ++ x'.u ++ x'.g <+: wb b' P n :=
        ⟨xs'.flatMap (fun s => s.u ++ s.g), by rw [← h']; simp⟩
      have hrest : (π ++ x.u ++ x.g) ++ xs.flatMap (fun s => s.u ++ s.g) = wb b P n := by
        rw [← h]; simp
      have hrest' : (π' ++ x'.u ++ x'.g) ++ xs'.flatMap (fun s => s.u ++ s.g) = wb b' P n := by
        rw [← h']; simp
      have hp1 : π ++ x.u <+: wb b P n := (List.prefix_append _ _).trans hu
      have hp1' : π' ++ x'.u <+: wb b' P n := (List.prefix_append _ _).trans hu'
      have d1 := (lw_prefix b n P _ hp1).2.1
      have d2 := (lw_prefix b n P _ hu).2.1
      have d1' := (lw_prefix b' n P _ hp1').2.1
      have d2' := (lw_prefix b' n P _ hu').2.1
      rw [lw_disp_append] at d2 d2'
      rw [d1] at d2
      rw [d1'] at d2'
      simp only [lw_sk_append] at d2 d2'
      rw [← hs, ← ha, ← hc] at d2'
      have piece := lw_piece b b' P n (π ++ x.u) (π' ++ x'.u) x.g x'.g hu hu'
        (by rw [lw_sk_append, lw_sk_append, hs, ha]) hc
        (δ + disp x.r - (dS n (sk π + sk x.u) - dS n (sk π))) y
        (by rw [lw_sk_append]; omega) (by rw [lw_sk_append]; omega)
      rw [lw_sk_append] at piece
      have ih' := ih xs' (π ++ x.u ++ x.g) (π' ++ x'.u ++ x'.g)
        (δ + disp x.r - (dS n (sk π + sk x.u) - dS n (sk π))) hrest hrest'
        (by simp only [lw_sk_append]; rw [hs, ha, hc]) hm
        (by simp only [lw_sk_append]; exact hy)
      simp only [lw_sk_append] at ih'
      simp only [List.flatMap_cons, lw_lamp_append, lw_disp_append, List.map_cons, piecesFrom,
        List.sum_cons]
      rw [← hr]
      have pz1 : dS n (sk π) + δ + disp x.r =
          dS n (sk π + sk x.u) + (δ + disp x.r - (dS n (sk π + sk x.u) - dS n (sk π))) := by
        omega
      have pz2 : dS n (sk π) + δ + (disp x.r + disp x.g) =
          dS n (sk π + sk x.u + sk x.g) +
            (δ + disp x.r - (dS n (sk π + sk x.u) - dS n (sk π))) := by
        omega
      have pz2' : dS n (sk π) + δ + (disp x.r + disp x'.g) =
          dS n (sk π + sk x.u + sk x.g) +
            (δ + disp x.r - (dS n (sk π + sk x.u) - dS n (sk π))) := by
        omega
      rw [pz1, pz2, pz2']
      omega

/-- The skeleton lengths of the factors of a factorisation of the witness word add up to
    `2 * P * n`. -/
theorem shape_total (b : Nat → Nat → Nat) (P n : Nat) (g0 : List LSym) (segs : List Seg)
    (h : weaveU g0 segs = wb b P n) :
    sk g0 + (segs.map (fun s => sk s.u + sk s.g)).sum = 2 * P * n := by
  rw [← sk_wb b P n, ← h]
  unfold weaveU
  rw [lw_sk_append, lw_sk_flatMap]
  simp only [lw_sk_append]

/-- The number of letters `t` in the arcs is the number of cells whose skeleton position
    lies in an arc; it is determined by the shape. -/
theorem arcT_eq (b : Nat → Nat → Nat) (P n : Nat) (_hn : 1 ≤ n) (g0 : List LSym)
    (segs : List Seg) (h : weaveU g0 segs = wb b P n) :
    arcT segs = ((arcs (shapeOf g0 segs)).map (fun ar => cellsIn P n ar.1 ar.2)).sum := by
  unfold arcs shapeOf
  exact lw_arcT_gen b P n segs g0 h

/-- **The difference formula.**  Two witness words with factorisations of the same shape:
    away from the exceptional positions, the lamps of the two words with replaced arcs
    differ by the differences of the matrix entries in the cells of the context pieces,
    each read at its column plus the shift of its piece. -/
theorem diff_formula (b b' : Nat → Nat → Nat) (P n : Nat) (_hn : 1 ≤ n)
    (g0 g0' : List LSym) (segs segs' : List Seg)
    (h : weaveU g0 segs = wb b P n) (h' : weaveU g0' segs' = wb b' P n)
    (hs : shapeOf g0 segs = shapeOf g0' segs')
    (y : Int) (hy : y ∉ excs n (shapeOf g0 segs)) :
    lampFrom (weaveR g0 segs) 0 y - lampFrom (weaveR g0' segs') 0 y =
      ((pieces n (shapeOf g0 segs)).map
        (fun pc => colDiff b b' P n pc.1 pc.2.1 (y - pc.2.2))).sum := by
  have hs1 : sk g0 = sk g0' := congrArg Prod.fst hs
  have hs2 : segs.map (fun s => (sk s.u, s.r, sk s.g)) =
      segs'.map (fun s => (sk s.u, s.r, sk s.g)) := congrArg Prod.snd hs
  unfold weaveU at h h'
  unfold excs pieces shapeOf at hy
  simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hy
  obtain ⟨⟨hy1, hy2⟩, hy⟩ := hy
  have d0 := (lw_prefix b n P g0 ⟨_, h⟩).2.1
  have d0' := (lw_prefix b' n P g0' ⟨_, h'⟩).2.1
  have gen := lw_diff_gen b b' P n y segs segs' g0 g0' 0 h h' hs1 hs2 hy
  have hsk0 : sk ([] : List LSym) = 0 := rfl
  have piece0 := lw_piece b b' P n [] [] g0 g0' ⟨_, h⟩ ⟨_, h'⟩ rfl hs1 0 y
    (by rw [hsk0]; omega) (by rw [hsk0, Nat.zero_add]; omega)
  simp only [hsk0, lw_dS_zero, Int.add_zero, Nat.zero_add] at piece0
  unfold weaveR pieces shapeOf
  simp only [List.map_cons, List.sum_cons]
  rw [lw_lamp_append, lw_lamp_append, Int.zero_add, Int.zero_add]
  have e0 : disp g0 = dS n (sk g0) + 0 := by rw [d0]; omega
  have e0' : disp g0' = dS n (sk g0) + 0 := by rw [d0', hs1]; omega
  rw [e0, e0']
  omega

end MCFGroups.Lamp
