/-
  The word problem of the lamplighter group `C_p ≀ ℤ` is not multiple context-free, for
  every `p ≥ 2`.
-/
import MCFGroups.LampCount
import MCFGroups.LampMix
import MCFGroups.LampGrammar
import MCFGroups.LampGroup

namespace MCFGroups.Lamp

private theorem le_sum_of_mem' {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

/-- All words of length at most `C1`. -/
private def words (C1 : Nat) : List (List LSym) := listsLe [LSym.a, LSym.A, LSym.t, LSym.T] C1

/-- All triples `(a, r, c)` with `a, c ≤ N` and `|r| ≤ C1`. -/
private def triples (N C1 : Nat) : List (Nat × List LSym × Nat) :=
  (List.range (N + 1)).flatMap (fun a => (words C1).flatMap (fun r =>
    (List.range (N + 1)).map (fun c => (a, r, c))))

/-- The configurations. -/
private def cfgs (N C1 k : Nat) : List Shape :=
  (List.range (N + 1)).flatMap (fun e0 => (listsLe (triples N C1) k).map (fun es => (e0, es)))

private theorem triples_length (N C1 : Nat) :
    (triples N C1).length ≤ (N + 1) * (5 ^ C1 * (N + 1)) := by
  unfold triples
  have hw : (words C1).length ≤ 5 ^ C1 := by
    have := listsLe_length [LSym.a, LSym.A, LSym.t, LSym.T] C1
    simpa [words] using this
  apply Nat.le_trans (length_flatMap_le _ _ (5 ^ C1 * (N + 1)) ?_)
  · simp
  · intro a _
    apply Nat.le_trans (length_flatMap_le _ _ (N + 1) ?_)
    · exact Nat.mul_le_mul_right _ hw
    · intro r _; simp

private theorem cfgs_length (N C1 k : Nat) :
    (cfgs N C1 k).length ≤ (5 ^ C1 + 1) ^ k * (N + 1) ^ (2 * k + 1) := by
  unfold cfgs
  apply Nat.le_trans (length_flatMap_le _ _ (((triples N C1).length + 1) ^ k) ?_)
  · rw [List.length_range]
    have ht := triples_length N C1
    have h2 : (triples N C1).length + 1 ≤ (5 ^ C1 + 1) * (N + 1) ^ 2 := by
      have hX : 0 < (N + 1) * (N + 1) := Nat.mul_pos (by omega) (by omega)
      have e1 : (N + 1) * (5 ^ C1 * (N + 1)) = 5 ^ C1 * ((N + 1) * (N + 1)) := by
        rw [Nat.mul_left_comm]
      have e2 : (5 ^ C1 + 1) * (N + 1) ^ 2 = 5 ^ C1 * ((N + 1) * (N + 1)) + (N + 1) * (N + 1) := by
        rw [Nat.pow_two, Nat.succ_mul]
      rw [e1] at ht
      rw [e2]
      omega
    calc (N + 1) * ((triples N C1).length + 1) ^ k
        ≤ (N + 1) * ((5 ^ C1 + 1) * (N + 1) ^ 2) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 k)
      _ = (5 ^ C1 + 1) ^ k * (N + 1) ^ (2 * k + 1) := by
          rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) 2 k, Nat.pow_succ]
          ac_rfl
  · intro e0 _
    simpa using listsLe_length (triples N C1) k

private theorem mem_cfgs (N C1 k : Nat) (g0 : List LSym) (segs : List Seg)
    (htot : sk g0 + (segs.map (fun s => sk s.u + sk s.g)).sum = N)
    (hk : segs.length ≤ k) (hr : repLen segs ≤ C1) : shapeOf g0 segs ∈ cfgs N C1 k := by
  unfold cfgs shapeOf
  rw [List.mem_flatMap]
  refine ⟨sk g0, by rw [List.mem_range]; omega, ?_⟩
  rw [List.mem_map]
  refine ⟨_, ?_, rfl⟩
  apply mem_listsLe
  · simpa using hk
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have h1 : sk s.u + sk s.g ≤ (segs.map (fun s => sk s.u + sk s.g)).sum :=
      le_sum_of_mem' (List.mem_map.mpr ⟨s, hs, rfl⟩)
    have h2 : s.r.length ≤ repLen segs := by
      unfold repLen; exact le_sum_of_mem' (List.mem_map.mpr ⟨s, hs, rfl⟩)
    unfold triples
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨sk s.u, by omega, s.r, ?_, sk s.g, by omega, rfl⟩
    show s.r ∈ listsLe _ C1
    apply mem_listsLe
    · omega
    · intro x _; cases x <;> simp

private theorem sum_cast (l : List Nat) (f : Nat → Nat) :
    (l.map (fun i => (f i : Int))).sum = (((l.map f).sum : Nat) : Int) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih]

private theorem nat_fill (p S : Nat) (hp : 0 < p) : p ∣ S + (p - S % p) % p := by
  have hd := Nat.div_add_mod S p
  have hm := Nat.mod_lt S hp
  generalize S / p = q at hd
  generalize S % p = r at hd hm ⊢
  subst hd
  by_cases hr : r = 0
  · subst hr; rw [Nat.sub_zero, Nat.mod_self]; exact ⟨q, by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega : p - r < p)]
    exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩

private theorem bOf_col (p n P : Nat) (hp : 0 < p) (hP : 1 ≤ P) (v : List Nat) (j : Nat) :
    (p : Int) ∣ ((List.range P).map (fun i => (bOf p n P v i j : Int))).sum := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [List.range_succ, List.map_append, List.sum_append]
  have e1 : (List.range Q).map (fun i => (bOf p n (Q + 1) v i j : Int)) =
      (List.range Q).map (fun i => ((v.getD (i * n + j) 0 : Nat) : Int)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold bOf; rw [ite_eq_left (by omega)]
  have e2 : bOf p n (Q + 1) v Q j =
      (p - ((List.range Q).map (fun i' => v.getD (i' * n + j) 0)).sum % p) % p := by
    unfold bOf; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [e1, sum_cast]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e2]
  generalize ((List.range Q).map (fun i' => v.getD (i' * n + j) 0)).sum = S
  have := nat_fill p S hp
  rw [Int.add_zero, ← Int.natCast_add, Int.natCast_dvd_natCast]
  exact this

/-- The combinatorial core. -/
theorem core (p : Nat) (hp : 2 ≤ p) : Core p := by
  intro k c R0 C1 hc
  have hp1 : 0 < p := by omega
  obtain ⟨k', hk'1, hkk'⟩ : ∃ k', 1 ≤ k' ∧ k ≤ k' := ⟨k + 1, by omega, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * k' + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * k' * c + 6 * k' + 1 := ⟨_, rfl⟩
  obtain ⟨ℓ, hL0, hexp⟩ := exp_beats_poly ((5 ^ C1 + 1) ^ k' * p ^ (2 * k' + 2)) (2 * P * B)
    (2 * k' + 1) (6 * R0 + 2 * k' + 3)
  obtain ⟨n, hn⟩ : ∃ n, n = B * ℓ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * k' * n := ⟨_, rfl⟩
  obtain ⟨N, hN0⟩ : ∃ N, N = 2 * P * n := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hnℓ : ℓ ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left ℓ (by omega)
  have hℓM : ℓ ≤ M := by
    have : n ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left n (by omega)
    omega
  have hPn : n ≤ P * n := Nat.le_mul_of_pos_left n (by omega)
  have hN : N + 1 = 2 * P * B * ℓ + 1 := by rw [hN0, hn, Nat.mul_assoc (2 * P) B ℓ]
  have hcl : (cfgs N C1 k').length * p ^ (2 * k' + 2) < p ^ ℓ := by
    have hc1 := cfgs_length N C1 k'
    rw [hN] at hc1
    calc (cfgs N C1 k').length * p ^ (2 * k' + 2)
        ≤ ((5 ^ C1 + 1) ^ k' * (2 * P * B * ℓ + 1) ^ (2 * k' + 1)) * p ^ (2 * k' + 2) :=
          Nat.mul_le_mul_right _ hc1
      _ = (5 ^ C1 + 1) ^ k' * p ^ (2 * k' + 2) * (2 * P * B * ℓ + 1) ^ (2 * k' + 1) := by
          rw [Nat.mul_right_comm]
      _ < 2 ^ ℓ := hexp
      _ ≤ p ^ ℓ := Nat.pow_le_pow_left hp ℓ
  have hlt : (cfgs N C1 k').length * p ^ (M - ℓ + (2 * k' + 2)) < p ^ M := by
    have hpm : p ^ M = p ^ (M - ℓ) * p ^ ℓ := by rw [← Nat.pow_add, Nat.sub_add_cancel hℓM]
    rw [Nat.pow_add, hpm, Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hcl (Nat.pow_pos hp1)
  obtain ⟨v, ⟨hvl, hvp⟩, hgood⟩ := union_bound p M (p ^ (M - ℓ + (2 * k' + 2))) (cfgs N C1 k')
    (fun κ v => Bad p k' c P n κ v) (by
      intro κ _ L hL hLm
      obtain ⟨K, hKn, hKM, hKl, hinj⟩ := bad_inj p k' c ℓ P B n M hp hk'1 hc hℓ1 hP hB hn hM κ
      have := count_bound p M K hKn hKM L hL (fun v hv => (hLm v hv).1)
        (fun v hv v' hv' h => hinj v v' (hLm v hv).1.1 (hLm v' hv').1.1 (hLm v hv).1.2
          (hLm v' hv').1.2 (hLm v hv).2 (hLm v' hv').2 h)
      exact Nat.le_trans this (Nat.pow_le_pow_right hp1 (by omega))) hlt
  refine ⟨wb (bOf p n P v) P n,
    wb_wp p _ P n (fun j _ => bOf_col p n P hp1 (by omega) v j), ?_, ?_, ?_⟩
  · rw [count_t_wb]; exact Nat.mul_pos (by omega) (by omega)
  · rw [count_t_wb]; omega
  · intro g0 segs hlen hw hc1 hc2 hrep hR
    rw [count_t_wb] at hc1 hc2
    apply hgood (shapeOf g0 segs) ?_ ⟨g0, segs, rfl, by omega, hw, hc1, hc2, hR⟩
    exact mem_cfgs N C1 k' g0 segs (by rw [shape_total _ P n g0 segs hw, hN0]) (by omega) hrep

/-- **The word problem of `C_p ≀ ℤ` is not multiple context-free.** -/
theorem lamplighter_not_mcf (p : Nat) (hp : 2 ≤ p) :
    ¬ ∃ (N : Type) (G : MCFG N LSym), ∀ w, G.Lang w ↔ LampWP p w :=
  not_mcf_of_core p (core p hp)

/-- The same statement with the word problem defined by evaluation in the group. -/
theorem lamplighter_not_mcf' (p : Nat) (hp : 2 ≤ p) :
    ¬ ∃ (N : Type) (G : MCFG N LSym), ∀ w, G.Lang w ↔
      wordVal (lampGrp p (by omega)) (lampVal p (by omega)) w = (lampGrp p (by omega)).one := by
  rintro ⟨N, G, hG⟩
  exact lamplighter_not_mcf p hp ⟨N, G, fun w => (hG w).trans (lampWP_iff p (by omega) w).symm⟩

end MCFGroups.Lamp
