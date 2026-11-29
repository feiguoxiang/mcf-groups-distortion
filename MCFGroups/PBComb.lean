/-
  Combinatorial lemmas for the projection bound: positive entries of lists, merging of
  non-empty components, enumeration of short lists, and the length of duplicate-free chains.
-/
import MCFGroups.PBBasic

namespace MCFGroups.PB

/-! ### Positive entries -/

theorem sum_map_const {α : Type} (c : Nat) : ∀ l : List α, (l.map (fun _ => c)).sum = l.length * c
  | [] => by simp
  | _ :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const c l, Nat.succ_mul]
    omega

def pos (n : Nat) : Nat := if n = 0 then 0 else 1

/-- Number of entries with positive measure. -/
def npos {α : Type} (f : α → Nat) (l : List α) : Nat := (l.map (fun x => pos (f x))).sum

theorem npos_cons {α : Type} (f : α → Nat) (a : α) (l : List α) :
    npos f (a :: l) = pos (f a) + npos f l := by
  simp [npos]

theorem npos_pos_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (hx : x ∈ l)
    (h : f x ≠ 0) : 1 ≤ npos f l := by
  have := le_sum_of_mem (fun x => pos (f x)) hx
  simp only [pos, h, ite_false] at this
  exact this

theorem eq_zero_of_npos_zero {α : Type} (f : α → Nat) {l : List α} (h : npos f l = 0)
    {x : α} (hx : x ∈ l) : f x = 0 := by
  apply Classical.byContradiction
  intro hne
  have := npos_pos_of_mem f hx hne
  omega

theorem sum_eq_zero_of_npos_zero {α : Type} (f : α → Nat) :
    ∀ l : List α, npos f l = 0 → (l.map f).sum = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [npos_cons] at h
    have ha : f a = 0 := by
      unfold pos at h; split at h <;> omega
    have := sum_eq_zero_of_npos_zero f l (by omega)
    simp [ha, this]

theorem lt_sum_of_npos_two {α : Type} (f : α → Nat) :
    ∀ l : List α, 2 ≤ npos f l → ∀ x ∈ l, f x < (l.map f).sum
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    rw [npos_cons] at h
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at hx
    have hp : pos (f a) ≤ 1 := by unfold pos; split <;> omega
    rcases hx with rfl | hx
    · -- the rest has a positive entry
      have h1 : 1 ≤ npos f l := by omega
      have : (l.map f).sum ≠ 0 := by
        intro h0
        have : npos f l = 0 := by
          unfold npos
          have hz : ∀ y ∈ l, f y = 0 := by
            intro y hy
            have := le_sum_of_mem f hy
            omega
          rw [List.map_congr_left (g := fun _ => 0) (fun y hy => by simp [pos, hz y hy]),
            sum_map_const, Nat.mul_zero]
        omega
      omega
    · by_cases ha : f a = 0
      · have h2 : 2 ≤ npos f l := by simp [pos, ha] at h; omega
        have := lt_sum_of_npos_two f l h2 x hx
        omega
      · have := le_sum_of_mem f hx
        omega

/-- If exactly one entry is positive, there is a position carrying it and all other
    entries vanish. -/
theorem unique_of_npos_one {α : Type} (f : α → Nat) :
    ∀ l : List α, npos f l = 1 →
      ∃ (c : Nat) (x : α), l[c]? = some x ∧ f x ≠ 0 ∧
        ∀ (i : Nat) (y : α), l[i]? = some y → i ≠ c → f y = 0
  | [], h => by simp [npos] at h
  | a :: l, h => by
    rw [npos_cons] at h
    by_cases ha : f a = 0
    · have h1 : npos f l = 1 := by simp [pos, ha] at h; omega
      obtain ⟨c, x, hc, hx, hu⟩ := unique_of_npos_one f l h1
      refine ⟨c + 1, x, by simpa using hc, hx, ?_⟩
      intro i y hi hne
      cases i with
      | zero => simp at hi; subst hi; exact ha
      | succ i => exact hu i y (by simpa using hi) (by omega)
    · have h0 : npos f l = 0 := by simp [pos, ha] at h; omega
      refine ⟨0, a, rfl, ha, ?_⟩
      intro i y hi hne
      cases i with
      | zero => omega
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        exact eq_zero_of_npos_zero f h0 (List.mem_of_getElem? hi)

theorem sum_single {α : Type} (h : α → Nat) :
    ∀ (l : List α) (c : Nat) (x : α), l[c]? = some x →
      (∀ (i : Nat) (y : α), l[i]? = some y → i ≠ c → h y = 0) → (l.map h).sum = h x
  | [], _, _, hc, _ => by simp at hc
  | a :: l, 0, x, hc, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    have : (l.map h).sum = 0 := by
      have hz : ∀ y ∈ l, h y = 0 := by
        intro y hy
        obtain ⟨i, hi, he⟩ := List.getElem_of_mem hy
        exact hu (i + 1) y (by simp [hi, he]) (by omega)
      rw [List.map_congr_left (g := fun _ => 0) hz, sum_map_const, Nat.mul_zero]
    simp [this]
  | a :: l, c + 1, x, hc, hu => by
    have ha : h a = 0 := hu 0 a rfl (by omega)
    have := sum_single h l c x (by simpa using hc)
      (fun i y hi hne => hu (i + 1) y (by simpa using hi) (by omega))
    simp [ha, this]

/-! ### Merging non-empty components -/

def ind {α : Type} : List α → Nat
  | [] => 0
  | _ :: _ => 1

/-- Number of non-empty components. -/
def cntNE {α : Type} (v : List (List α)) : Nat := (v.map ind).sum

theorem ind_le_one {α : Type} (u : List α) : ind u ≤ 1 := by
  cases u <;> simp [ind]

theorem ind_eq_zero {α : Type} {u : List α} : ind u = 0 ↔ u = [] := by
  cases u <;> simp [ind]

theorem ind_append_le {α : Type} (u w : List α) : ind (u ++ w) ≤ ind u + ind w := by
  cases u <;> cases w <;> simp [ind]

theorem cntNE_le_length {α : Type} (v : List (List α)) : cntNE v ≤ v.length := by
  induction v with
  | nil => simp [cntNE]
  | cons u v ih =>
    have := ind_le_one u
    simp only [cntNE, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Concatenation of the components with indices `J`. -/
def fl {α : Type} (t : List (List α)) (J : List Nat) : List α :=
  (J.map (fun j => t.getD j [])).flatten

theorem ind_fl_le {α : Type} (t : List (List α)) (J : List Nat) :
    ind (fl t J) ≤ (J.map (fun j => ind (t.getD j []))).sum := by
  induction J with
  | nil => simp [fl, ind]
  | cons j J ih =>
    have := ind_append_le (t.getD j []) (fl t J)
    simp only [fl, List.map_cons, List.flatten_cons, List.sum_cons] at ih this ⊢
    omega

theorem fl_nil_of {α : Type} (t : List (List α)) :
    ∀ J : List Nat, (J.map (fun j => ind (t.getD j []))).sum = 0 → fl t J = []
  | [], _ => by simp [fl]
  | j :: J, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have h1 : t.getD j [] = [] := ind_eq_zero.mp (by omega)
    have h2 := fl_nil_of t J (by omega)
    simp only [fl, List.map_cons, List.flatten_cons] at h2 ⊢
    rw [h1, h2]; rfl

theorem fl_eq_of {α : Type} (t : List (List α)) :
    ∀ J : List Nat, (J.map (fun j => ind (t.getD j []))).sum ≤ 1 →
      ∀ j ∈ J, t.getD j [] ≠ [] → fl t J = t.getD j []
  | [], _, j, hj, _ => by simp at hj
  | j' :: J, h, j, hj, hne => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases h' : t.getD j' [] = []
    · have hjj : j ≠ j' := fun e => hne (e ▸ h')
      have hjJ : j ∈ J := by
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact absurd rfl hjj
        · exact hj
      have := fl_eq_of t J (by omega) j hjJ hne
      simp only [fl, List.map_cons, List.flatten_cons] at this ⊢
      rw [h', this]; rfl
    · have hi : ind (t.getD j' []) = 1 := by
        have := ind_le_one (t.getD j' [])
        have : ind (t.getD j' []) ≠ 0 := fun e => h' (ind_eq_zero.mp e)
        omega
      have h0 := fl_nil_of t J (by omega)
      have hjj : j = j' := by
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · rfl
        · exfalso
          have := le_sum_of_mem (fun j => ind (t.getD j [])) hj
          have : ind (t.getD j []) ≠ 0 := fun e => hne (ind_eq_zero.mp e)
          omega
      subst hjj
      simp only [fl, List.map_cons, List.flatten_cons] at h0 ⊢
      rw [h0]; simp

theorem pointwise_eq_of_sum {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map g).sum ≤ (l.map f).sum → ∀ x ∈ l, g x ≤ f x
  | [], _, _, x, hx => by simp at hx
  | a :: l, hle, hs, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hs
    have ha := hle a List.mem_cons_self
    have hl := sum_le_sum_of_le f g l (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact pointwise_eq_of_sum f g l (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        (by omega) x hx

theorem sum_flatten_map {β : Type} (g : β → Nat) :
    ∀ Js : List (List β), (Js.flatten.map g).sum = (Js.map (fun J => (J.map g).sum)).sum
  | [] => by simp
  | J :: Js => by
    simp only [List.flatten_cons, List.map_append, List.sum_append_nat, List.map_cons,
      List.sum_cons, sum_flatten_map g Js]

/-- Merging the components of `t` along a partition `Js` of its indices does not increase
    the number of non-empty components, and if the number stays the same then every non-empty
    component of `t` is a component of the result. -/
theorem merge_cntNE {α : Type} (t : List (List α)) (Js : List (List Nat))
    (hnd : Js.flatten.Nodup) (hmem : ∀ j, j ∈ Js.flatten ↔ j < t.length) :
    cntNE (Js.map (fl t)) ≤ cntNE t ∧
      (cntNE (Js.map (fl t)) = cntNE t → ∀ e ∈ t, e = [] ∨ e ∈ Js.map (fl t)) := by
  let g : Nat → Nat := fun j => ind (t.getD j [])
  have hperm : Js.flatten.Perm (List.range t.length) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr (fun j => by rw [hmem, List.mem_range])
  have ht : cntNE t = (Js.map (fun J => (J.map g).sum)).sum := by
    unfold cntNE
    rw [← range_map_getD ind [] t, ← sum_flatten_map g Js]
    exact ((hperm.map g).sum_nat).symm
  have hv : cntNE (Js.map (fl t)) = (Js.map (fun J => ind (fl t J))).sum := by
    simp [cntNE, List.map_map, Function.comp_def]
  have hle := sum_le_sum_of_le (fun J => ind (fl t J)) (fun J => (J.map g).sum) Js
    (fun J _ => ind_fl_le t J)
  refine ⟨by omega, ?_⟩
  intro heq e he
  by_cases he0 : e = []
  · exact Or.inl he0
  · right
    have hpw := pointwise_eq_of_sum (fun J => ind (fl t J)) (fun J => (J.map g).sum) Js
      (fun J _ => ind_fl_le t J) (by omega)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hjm : j ∈ Js.flatten := (hmem j).mpr hj
    obtain ⟨J, hJ, hjJ⟩ := List.mem_flatten.mp hjm
    have hgd : t.getD j [] = t[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have h1 : (J.map (fun j => ind (t.getD j []))).sum ≤ ind (fl t J) := hpw J hJ
    have h2 := ind_le_one (fl t J)
    have := fl_eq_of t J (by omega) j hjJ (by rw [hgd]; exact he0)
    rw [List.mem_map]
    exact ⟨J, hJ, by rw [this, hgd]⟩

/-! ### Short lists over a finite alphabet -/

def allLists {α : Type} (D : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: D.flatMap (fun d => (allLists D n).map (d :: ·))

theorem mem_allLists {α : Type} (D : List α) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → (∀ e ∈ l, e ∈ D) → l ∈ allLists D n
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [allLists, this]
  | n + 1, [], _, _ => by simp [allLists]
  | n + 1, d :: l, hl, hD => by
    simp only [allLists, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    refine ⟨d, hD d List.mem_cons_self, l, ?_, rfl⟩
    exact mem_allLists D n l (by simp at hl; omega) (fun e he => hD e (List.mem_cons_of_mem _ he))

theorem length_allLists {α : Type} (D : List α) :
    ∀ n, (allLists D n).length ≤ (D.length + 1) ^ n
  | 0 => by simp [allLists]
  | n + 1 => by
    have ih := length_allLists D n
    simp only [allLists, List.length_cons, List.length_flatMap, List.length_map]
    rw [sum_map_const]
    have hp : 1 ≤ (D.length + 1) ^ n := Nat.pow_pos_iff.mpr (Or.inl (by omega))
    have := Nat.mul_le_mul_left D.length ih
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_comm ((D.length + 1) ^ n) D.length]
    omega

/-! ### Duplicate-free chains -/

inductive Ch {α : Type} (R : α → α → Prop) : List α → Prop where
  | nil : Ch R []
  | single (a : α) : Ch R [a]
  | cons (a b : α) (l : List α) : R a b → Ch R (b :: l) → Ch R (a :: b :: l)

theorem Ch.tail {α : Type} {R : α → α → Prop} {a : α} {l : List α} (h : Ch R (a :: l)) :
    Ch R l := by
  cases h with
  | single => exact Ch.nil
  | cons _ _ _ _ h => exact h

section Chains

variable {α : Type} (R : α → α → Prop) (f : α → Nat) (S : α → α → Prop)

theorem chain_level
    (hR : ∀ a b, R a b → f a ≤ f b ∧ (f a = f b → S a b))
    (htr : ∀ a b c, S a b → S b c → S a c) :
    ∀ (x : α) (p : List α), Ch R (x :: p) → ∀ y ∈ p, f x ≤ f y ∧ (f y = f x → S x y)
  | _, [], _, y, hy => by simp at hy
  | x, z :: p, h, y, hy => by
    cases h with
    | cons _ _ _ hxz hrest =>
      have h1 := hR x z hxz
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨h1.1, fun e => h1.2 e.symm⟩
      · have ih := chain_level hR htr z p hrest y hy
        refine ⟨by omega, fun e => ?_⟩
        have e1 : f x = f z := by omega
        exact htr _ _ _ (h1.2 e1) (ih.2 (by omega))

theorem chain_level_count
    (hR : ∀ a b, R a b → f a ≤ f b ∧ (f a = f b → S a b))
    (htr : ∀ a b c, S a b → S b c → S a c)
    (E : α → List α) (M : Nat)
    (hE : ∀ x y, S x y → y ∈ E x) (hself : ∀ x, x ∈ E x) (hM : ∀ x, (E x).length ≤ M) :
    ∀ (p : List α), Ch R p → p.Nodup → ∀ ℓ, (p.filter (fun x => f x = ℓ)).length ≤ M
  | [], _, _, ℓ => by simp
  | x :: p, h, hnd, ℓ => by
    by_cases hx : f x = ℓ
    · subst hx
      have hsub : (x :: p).filter (fun y => f y = f x) ⊆ E x := by
        intro y hy
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons] at hy
        rcases hy with ⟨rfl | hy, hfy⟩
        · exact hself _
        · exact hE x y ((chain_level R f S hR htr x p h y hy).2 hfy)
      have := List.Nodup.length_le_of_subset (hnd.sublist List.filter_sublist) hsub
      exact Nat.le_trans this (hM x)
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      exact chain_level_count hR htr E M hE hself hM p h.tail (List.nodup_cons.mp hnd).2 _

theorem length_filter_lt_succ (p : List α) (n : Nat) :
    (p.filter (fun x => f x < n + 1)).length =
      (p.filter (fun x => f x < n)).length + (p.filter (fun x => f x = n)).length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases h1 : f a < n
    · have h2 : f a < n + 1 := by omega
      have h3 : ¬ f a = n := by omega
      rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simpa using h3)]
      simp only [List.length_cons]; omega
    · by_cases h3 : f a = n
      · have h2 : f a < n + 1 := by omega
        rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_pos (by simpa using h3)]
        simp only [List.length_cons]; omega
      · have h2 : ¬ f a < n + 1 := by omega
        rw [List.filter_cons_of_neg (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_neg (by simpa using h3)]
        exact ih

theorem chain_length_le
    (hR : ∀ a b, R a b → f a ≤ f b ∧ (f a = f b → S a b))
    (htr : ∀ a b c, S a b → S b c → S a c)
    (E : α → List α) (M : Nat)
    (hE : ∀ x y, S x y → y ∈ E x) (hself : ∀ x, x ∈ E x) (hM : ∀ x, (E x).length ≤ M)
    (k : Nat) (p : List α) (hp : Ch R p) (hnd : p.Nodup) (hk : ∀ x ∈ p, f x ≤ k) :
    p.length ≤ (k + 1) * M := by
  have hlev := chain_level_count R f S hR htr E M hE hself hM p hp hnd
  have : ∀ n, (p.filter (fun x => f x < n)).length ≤ n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [length_filter_lt_succ, Nat.succ_mul]
      have := hlev n
      omega
  have hall : p.filter (fun x => f x < k + 1) = p := by
    rw [List.filter_eq_self]
    intro x hx
    have := hk x hx
    simp; omega
  have := this (k + 1)
  rw [hall] at this
  exact this

end Chains

end MCFGroups.PB
