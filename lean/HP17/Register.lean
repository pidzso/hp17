import Mathlib

/-!
# Admissible functions (Sections 3 and 4)

Words of length `d` are maps `Fin d → Bool`.  `sh x s` is the shift `x₂ ⋯ x_d s`, `pre x b` is `x`
with its first letter replaced by `b`, and `cc` is the complemented cycling register.
`Admissible φ` is the hypothesis of Theorem 15: condition (S), and the shift graph `G_φ` strongly
connected with period 2.  `exists_admissible` proves that an admissible function exists for every
`d ≥ 3` (Proposition 22).
-/

namespace HP17

variable {d : ℕ}

/-- The shift `x₂ ⋯ x_d s`. -/
def sh (x : Fin d → Bool) (s : Bool) : Fin d → Bool :=
  fun i => if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else s

/-- `x` with its first letter replaced by `b`. -/
def pre (x : Fin d → Bool) (b : Bool) : Fin d → Bool :=
  fun i => if i.val = 0 then b else x i

/-- Condition (S): `φ(0v) + φ(1v) + φ(v0) + φ(v1) = 2`, where `v` is `x` without its first
letter. -/
def StarCond (φ : (Fin d → Bool) → Bool) : Prop :=
  ∀ x, (φ (pre x false)).toNat + (φ (pre x true)).toNat
    + (φ (sh x false)).toNat + (φ (sh x true)).toNat = 2

/-- The edges of the shift graph `G_φ`. -/
def GEdge (φ : (Fin d → Bool) → Bool) (x y : Fin d → Bool) : Prop :=
  ∃ s, y = sh x s ∧ φ y ≠ φ x

/-- Walks of a given length. -/
inductive WalkN {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (x : α) : WalkN R 0 x x
  | succ {k : ℕ} {x y z : α} : R x y → WalkN R k y z → WalkN R (k + 1) x z

def StronglyConnected (φ : (Fin d → Bool) → Bool) : Prop :=
  ∀ x y, ∃ l, WalkN (GEdge φ) l x y

/-- The greatest common divisor of the lengths of the closed walks of `G_φ` is 2. -/
def PeriodTwo (φ : (Fin d → Bool) → Bool) : Prop :=
  (∀ x l, WalkN (GEdge φ) l x x → 2 ∣ l) ∧
    ∀ q : ℕ, (∀ x l, WalkN (GEdge φ) l x x → q ∣ l) → q ∣ 2

def Admissible (φ : (Fin d → Bool) → Bool) : Prop :=
  StarCond φ ∧ StronglyConnected φ ∧ PeriodTwo φ

theorem WalkN.trans {α : Type*} {R : α → α → Prop} {k l : ℕ} {x y z : α}
    (h1 : WalkN R k x y) (h2 : WalkN R l y z) : WalkN R (k + l) x z := by
  induction h1 with
  | zero x => simpa using h2
  | succ hr _ ih => rw [Nat.add_right_comm]; exact WalkN.succ hr (ih h2)

theorem WalkN.single {α : Type*} {R : α → α → Prop} {x y : α} (h : R x y) : WalkN R 1 x y :=
  WalkN.succ h (WalkN.zero y)

theorem walkN_of_reach {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ∃ l, WalkN R l x y := by
  induction h with
  | refl => exact ⟨0, WalkN.zero x⟩
  | tail _ hr ih => obtain ⟨l, hl⟩ := ih; exact ⟨l + 1, hl.trans (WalkN.single hr)⟩

section register

variable [NeZero d]

/-- The complemented cycling register `x₁ x₂ ⋯ x_d ↦ x₂ ⋯ x_d x̄₁`. -/
def cc (x : Fin d → Bool) : Fin d → Bool := sh x (!(x 0))

theorem dpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)

theorem sh_pre (x : Fin d → Bool) (b s : Bool) : sh (pre x b) s = sh x s := by
  funext i; simp only [sh, pre]; split <;> simp

theorem pre_pre (x : Fin d → Bool) (b c : Bool) : pre (pre x b) c = pre x c := by
  funext i; simp only [pre]; split <;> rfl

theorem pre_self (x : Fin d → Bool) : pre x (x 0) = x := by
  funext i; simp only [pre]; split
  · next h => congr 1; exact Fin.ext (by simpa using h.symm)
  · rfl

theorem pre_zero (x : Fin d → Bool) (b : Bool) : pre x b 0 = b := by simp [pre]

theorem cc_pre (x : Fin d → Bool) (b : Bool) : cc (pre x b) = sh x (!b) := by
  rw [cc, pre_zero, sh_pre]

/-- The antiperiodic extension of `x`. -/
def E (x : Fin d → Bool) (j : ℕ) : Bool :=
  xor (x ⟨j % d, Nat.mod_lt _ dpos⟩) (decide ((j / d) % 2 = 1))

theorem E_add_mul (x : Fin d → Bool) {r : ℕ} (hr : r < d) (q : ℕ) :
    E x (r + q * d) = xor (x ⟨r, hr⟩) (decide (q % 2 = 1)) := by
  unfold E
  have h1 : (r + q * d) % d = r := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h2 : (r + q * d) / d = q := by
    rw [Nat.add_mul_div_right _ _ dpos, Nat.div_eq_of_lt hr, zero_add]
  simp only [h1, h2]

theorem cc_iterate (x : Fin d → Bool) (k : ℕ) (i : Fin d) : (cc^[k] x) i = E x (i.val + k) := by
  induction k generalizing i with
  | zero =>
    have := E_add_mul x i.2 0
    simp only [zero_mul, add_zero] at this
    simp [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [cc, sh]
    split
    · next h => rw [ih]; congr 1; simp only []; omega
    · next h =>
      have hi : i.val + 1 = d := by have := i.2; omega
      rw [ih]
      have e : i.val + (k + 1) = k + d := by omega
      rw [e]
      unfold E
      have h1 : (k + d) % d = k % d := Nat.add_mod_right _ _
      have h2 : (k + d) / d = k / d + 1 := Nat.add_div_right _ dpos
      simp only [h1, h2, Fin.val_zero, zero_add]
      by_cases hp : (k / d) % 2 = 1
      · have : ¬ ((k / d + 1) % 2 = 1) := by omega
        simp [hp, this]
      · have : (k / d + 1) % 2 = 1 := by omega
        simp [hp, this]

theorem cc_iterate_two_mul (x : Fin d → Bool) : cc^[2 * d] x = x := by
  funext i
  rw [cc_iterate, E_add_mul x i.2 2]
  simp

variable {φ : (Fin d → Bool) → Bool}

/-- `φ` is `Π`-alternating. -/
def Alt (φ : (Fin d → Bool) → Bool) : Prop := ∀ x, φ (cc x) = !φ x

/-- The tail of `x` is a join of `φ`. -/
def Join (φ : (Fin d → Bool) → Bool) (x : Fin d → Bool) : Prop :=
  φ (pre x false) = φ (pre x true)

theorem Alt.iterate (h : Alt φ) (x : Fin d → Bool) (k : ℕ) :
    φ (cc^[k] x) = xor (φ x) (decide (k % 2 = 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', h, ih]
    by_cases hp : k % 2 = 1
    · have : ¬ ((k + 1) % 2 = 1) := by omega
      simp [hp, this]
    · have : (k + 1) % 2 = 1 := by omega
      simp [hp, this]

/-- Lemma 17, first part. -/
theorem Alt.starCond (h : Alt φ) : StarCond φ := by
  intro x
  have h1 : φ (sh x false) = !φ (pre x true) := by rw [← h, cc_pre]; rfl
  have h2 : φ (sh x true) = !φ (pre x false) := by rw [← h, cc_pre]; rfl
  rw [h1, h2]
  cases φ (pre x false) <;> cases φ (pre x true) <;> rfl

theorem Alt.edge_cc (h : Alt φ) (x : Fin d → Bool) : GEdge φ x (cc x) :=
  ⟨!(x 0), rfl, by rw [h]; cases φ x <;> simp⟩

/-- Lemma 17, second part: the join edges `bv → vb`. -/
theorem Alt.edge_join (h : Alt φ) {x : Fin d → Bool} (hj : Join φ x) (b : Bool) :
    GEdge φ (pre x b) (sh x b) := by
  refine ⟨b, (sh_pre x b b).symm, ?_⟩
  have e : sh x b = cc (pre x (!b)) := by rw [cc_pre]; simp
  rw [e, h]
  unfold Join at hj
  cases b
  · simp only [Bool.not_false]; rw [← hj]; cases φ (pre x false) <;> simp
  · simp only [Bool.not_true]; rw [hj]; cases φ (pre x true) <;> simp

theorem Join.pre {x : Fin d → Bool} (hj : Join φ x) (b : Bool) : Join φ (pre x b) := by
  unfold Join at *; rwa [pre_pre, pre_pre]

abbrev Reach (φ : (Fin d → Bool) → Bool) := Relation.ReflTransGen (GEdge φ)

theorem Alt.reach_iterate (h : Alt φ) (x : Fin d → Bool) (k : ℕ) : Reach φ x (cc^[k] x) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tail (h.edge_cc _)

theorem Alt.reach_back (h : Alt φ) (x : Fin d → Bool) : Reach φ (cc x) x := by
  have := h.reach_iterate (cc x) (2 * d - 1)
  have e : cc^[2 * d - 1] (cc x) = x := by
    rw [← Function.iterate_succ_apply]
    have : (2 * d - 1).succ = 2 * d := by have := dpos (d := d); omega
    rw [this, cc_iterate_two_mul]
  rwa [e] at this

theorem Alt.reach_symm_edge (h : Alt φ) {x y : Fin d → Bool} (he : GEdge φ x y) :
    Reach φ y x := by
  obtain ⟨s, rfl, hne⟩ := he
  by_cases hs : s = !(x 0)
  · subst hs; exact h.reach_back x
  · have hs' : s = x 0 := by cases s <;> cases hx : x 0 <;> simp_all
    subst hs'
    have e : sh x (x 0) = cc (pre x (!(x 0))) := by rw [cc_pre]; simp
    rw [e] at hne ⊢
    rw [h] at hne
    have hj : Join φ x := by
      unfold Join
      have h3 := pre_self x
      cases hx : x 0 <;> rw [hx] at hne h3 <;> simp only [Bool.not_false, Bool.not_true] at hne
      · rw [h3]; cases h4 : φ (pre x true) <;> cases h5 : φ x <;> simp_all
      · rw [h3]; cases h4 : φ (pre x false) <;> cases h5 : φ x <;> simp_all
    have e1 := h.reach_back (pre x (!(x 0)))
    have e2 := h.edge_join hj (!(x 0))
    have e3 : sh x (!(x 0)) = cc x := rfl
    rw [e3] at e2
    exact (e1.tail e2).trans (h.reach_back x)

theorem Alt.reach_symm (h : Alt φ) {x y : Fin d → Bool} (hr : Reach φ x y) : Reach φ y x := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact (h.reach_symm_edge he).trans ih

/-- Every edge of `G_φ` changes `φ`: closed walks have even length. -/
theorem walk_parity {l : ℕ} {x y : Fin d → Bool} (hw : WalkN (GEdge φ) l x y) :
    φ y = xor (φ x) (decide (l % 2 = 1)) := by
  induction hw with
  | zero x => simp
  | @succ k x y z he _ ih =>
    obtain ⟨s, -, hne⟩ := he
    rw [ih]
    by_cases hp : k % 2 = 1
    · have : ¬ ((k + 1) % 2 = 1) := by omega
      simp only [hp, this, decide_true, decide_false]
      cases h1 : φ y <;> cases h2 : φ x <;> simp_all
    · have : (k + 1) % 2 = 1 := by omega
      simp only [hp, this, decide_true, decide_false]
      cases h1 : φ y <;> cases h2 : φ x <;> simp_all

theorem closed_even {l : ℕ} {x : Fin d → Bool} (hw : WalkN (GEdge φ) l x x) : 2 ∣ l := by
  have := walk_parity hw
  by_cases hp : l % 2 = 1
  · simp only [hp, decide_true] at this; cases h : φ x <;> simp [h] at this
  · omega

theorem Alt.walk_iterate (h : Alt φ) (x : Fin d → Bool) (k : ℕ) :
    WalkN (GEdge φ) k x (cc^[k] x) := by
  induction k with
  | zero => exact WalkN.zero x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (WalkN.single (h.edge_cc _))

end register

end HP17
