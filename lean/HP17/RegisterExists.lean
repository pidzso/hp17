import HP17.Register

/-!
# Existence of admissible functions (Proposition 22, `d ≥ 3`)

The argument follows Section 4 with one change of presentation.  Instead of fixing a spanning tree
of the graph `Γ_d` of register cycles, we take a `Π`-alternating function, with `10^{d-2}` a join,
whose set of words reachable from `0^d` is largest; if a word were unreachable, the connectivity of
`Γ_d` (Lemma 18) gives a label `v` with `0v`, `1v` on different sides, and complementing the
function outside the reachable set makes `v` a join and enlarges the set (the step of Lemma 19
along one edge).  Period 2 is obtained as in Lemmas 20 and 21: from the 2-cycle
`0101⋯0 ↔ 1010⋯1` for odd `d`, and from closed walks of lengths `2d` and `2d + 2` for even `d`.
-/

namespace HP17

open Classical

variable {d : ℕ} [NeZero d]

def x0 : Fin d → Bool := fun _ => false
/-- `110^{d-2}` -/
def uu : Fin d → Bool := fun i => decide (i.val < 2)
/-- `010^{d-2}` -/
def vv : Fin d → Bool := fun i => decide (i.val = 1)
/-- `10^{d-1}` -/
def a1 : Fin d → Bool := fun i => decide (i.val = 0)
/-- `1^{d-1}0` -/
def a2 : Fin d → Bool := fun i => decide (i.val + 1 < d)
/-- `01^{d-2}0` -/
def a3 : Fin d → Bool := fun i => decide (0 < i.val ∧ i.val + 1 < d)

theorem pre_vv_false : pre (vv : Fin d → Bool) false = vv := by
  funext i; simp only [pre, vv]; split
  · next h => simp [h]
  · rfl

theorem pre_vv_true : pre (vv : Fin d → Bool) true = uu := by
  funext i; simp only [pre, vv, uu]; split
  · next h => simp [h]
  · next h => congr 1; apply propext; omega

theorem pre_a3_false : pre (a3 : Fin d → Bool) false = a3 := by
  funext i; simp only [pre, a3]; split
  · next h => simp [h]
  · rfl

theorem pre_a3_true (hd : 3 ≤ d) : pre (a3 : Fin d → Bool) true = a2 := by
  funext i; simp only [pre, a3, a2]; split
  · next h => simp [h]; omega
  · next h => congr 1; apply propext; omega

theorem sh_vv_false (hd : 3 ≤ d) : sh (vv : Fin d → Bool) false = a1 := by
  funext i; simp only [sh, vv, a1]; split
  · next h => congr 1; apply propext; omega
  · next h => symm; rw [decide_eq_false_iff_not]; omega

theorem cc_uu (hd : 3 ≤ d) : cc (uu : Fin d → Bool) = a1 := by
  funext i; simp only [cc, sh, uu, a1]; split
  · next h => congr 1; apply propext; omega
  · next h =>
    have : ¬ (i.val = 0) := by omega
    simp [this]

theorem uu_orbit (hd : 3 ≤ d) : cc^[2 * d - 2] (x0 : Fin d → Bool) = uu := by
  funext i
  rw [cc_iterate]
  by_cases h : i.val < 2
  · have e : i.val + (2 * d - 2) = (i.val + d - 2) + 1 * d := by omega
    rw [e, E_add_mul _ (by omega : i.val + d - 2 < d) 1]
    simp [x0, uu, h]
  · have e : i.val + (2 * d - 2) = (i.val - 2) + 2 * d := by omega
    rw [e, E_add_mul _ (by have := i.2; omega : i.val - 2 < d) 2]
    simp [x0, uu, h]

theorem a1_orbit (hd : 3 ≤ d) : cc^[d + 2] (a1 : Fin d → Bool) = a2 := by
  funext i
  rw [cc_iterate]
  have hi := i.2
  by_cases h : i.val + 2 < d
  · have e : i.val + (d + 2) = (i.val + 2) + 1 * d := by omega
    rw [e, E_add_mul _ h 1]
    have : i.val + 1 < d := by omega
    simp [a1, a2, this]
  · by_cases h2 : i.val + 2 = d
    · have e : i.val + (d + 2) = 0 + 2 * d := by omega
      rw [e, E_add_mul _ (by omega : 0 < d) 2]
      have : i.val + 1 < d := by omega
      simp [a1, a2, this]
    · have e : i.val + (d + 2) = 1 + 2 * d := by omega
      rw [e, E_add_mul _ (by omega : 1 < d) 2]
      have : ¬ (i.val + 1 < d) := by omega
      simp [a1, a2, this]

theorem a3_orbit (hd : 3 ≤ d) : cc^[d - 1] (a3 : Fin d → Bool) = vv := by
  funext i
  rw [cc_iterate]
  have hi := i.2
  by_cases h : i.val = 0
  · have e : i.val + (d - 1) = (d - 1) + 0 * d := by omega
    rw [e, E_add_mul _ (by omega : d - 1 < d) 0]
    simp [a3, vv, h]
    omega
  · have e : i.val + (d - 1) = (i.val - 1) + 1 * d := by omega
    rw [e, E_add_mul _ (by omega : i.val - 1 < d) 1]
    simp only [a3, vv]
    by_cases h1 : i.val = 1
    · simp [h1]
    · have : 0 < i.val - 1 ∧ i.val - 1 + 1 < d := by omega
      simp [h1, this]

theorem E_x0 {r : ℕ} (hr : r < d) (q : ℕ) :
    E (x0 : Fin d → Bool) (r + q * d) = decide (q % 2 = 1) := by
  rw [E_add_mul _ hr]; simp [x0]

/-- `010^{d-2}` is not on the register cycle of `0^d` (the cycles `C₁ ≠ C₂` of Lemma 21). -/
theorem vv_not_orbit (hd : 3 ≤ d) (k : ℕ) : cc^[k] (x0 : Fin d → Bool) ≠ vv := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2, by omega⟩
  rw [cc_iterate] at h0 h1 h2
  simp only [vv, zero_add] at h0 h1 h2
  have hr : k % d < d := Nat.mod_lt _ (by omega)
  have hk : k = k % d + (k / d) * d := by
    have := Nat.mod_add_div k d; rw [mul_comm] at this; omega
  generalize k % d = r at hr hk
  generalize k / d = q at hk
  subst hk
  rw [E_x0 hr] at h0
  by_cases c1 : r + 2 < d
  · rw [show 1 + (r + q * d) = (r + 1) + q * d by ring, E_x0 (by omega)] at h1
    rw [h1] at h0; simp at h0
  · by_cases c2 : r + 2 = d
    · rw [show 1 + (r + q * d) = (r + 1) + q * d by ring, E_x0 (by omega)] at h1
      rw [h1] at h0; simp at h0
    · rw [show 1 + (r + q * d) = 0 + (q + 1) * d by
        have : r + 1 = d := by omega
        rw [add_mul, one_mul, ← this]; ring, E_x0 (by omega)] at h1
      rw [show 2 + (r + q * d) = 1 + (q + 1) * d by
        have : r + 1 = d := by omega
        rw [add_mul, one_mul, ← this]; ring, E_x0 (by omega)] at h2
      rw [h1] at h2; simp at h2

/-! ### A first alternating function with the join `10^{d-2}` -/

def parN (y : Fin d → Bool) : ℕ := ∑ i, (y i).toNat

omit [NeZero d] in
theorem parN_cc_aux (e : ℕ) (y : Fin (e + 1) → Bool) :
    parN (cc y) + (y 0).toNat = parN y + (!(y 0)).toNat := by
  unfold parN
  rw [Fin.sum_univ_castSucc (fun i => ((cc y) i).toNat), Fin.sum_univ_succ (fun i => (y i).toNat)]
  have h1 : ∀ i : Fin e, cc y (Fin.castSucc i) = y (Fin.succ i) := by
    intro i
    simp only [cc, sh, Fin.val_castSucc]
    have hlt : i.val + 1 < e + 1 := by have := i.2; omega
    simp only [hlt, ↓reduceDIte]
    rfl
  have h2 : cc y (Fin.last e) = !(y 0) := by
    simp only [cc, sh, Fin.val_last]
    have hge : ¬ (e + 1 < e + 1) := by omega
    simp only [hge, ↓reduceDIte]
  simp only [h1, h2]
  ring

theorem parN_cc (y : Fin d → Bool) : parN (cc y) + (y 0).toNat = parN y + (!(y 0)).toNat := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := dpos (d := d); omega⟩
  exact parN_cc_aux e y

def φpar (y : Fin d → Bool) : Bool := decide (parN y % 2 = 1)

theorem φpar_alt : Alt (φpar : (Fin d → Bool) → Bool) := by
  intro y
  have := parN_cc y
  unfold φpar
  cases h : y 0 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Bool.not_false,
    Bool.not_true, add_zero] at this
  · by_cases hp : parN y % 2 = 1
    · have : ¬ (parN (cc y) % 2 = 1) := by omega
      simp [hp, this]
    · have : parN (cc y) % 2 = 1 := by omega
      simp [hp, this]
  · by_cases hp : parN y % 2 = 1
    · have : ¬ (parN (cc y) % 2 = 1) := by omega
      simp [hp, this]
    · have : parN (cc y) % 2 = 1 := by omega
      simp [hp, this]

noncomputable def φ0 (y : Fin d → Bool) : Bool :=
  xor (φpar y) (decide (∃ k, cc^[k] (x0 : Fin d → Bool) = y))

theorem orbit_cc_iff (y : Fin d → Bool) :
    (∃ k, cc^[k] (x0 : Fin d → Bool) = cc y) ↔ ∃ k, cc^[k] (x0 : Fin d → Bool) = y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨2 * d - 1 + k, ?_⟩
    rw [Function.iterate_add_apply, hk, ← Function.iterate_succ_apply]
    have : (2 * d - 1).succ = 2 * d := by have := dpos (d := d); omega
    rw [this, cc_iterate_two_mul]
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩

theorem φ0_alt : Alt (φ0 : (Fin d → Bool) → Bool) := by
  intro y
  unfold φ0
  rw [φpar_alt y]
  simp only [orbit_cc_iff]
  cases φpar y <;> simp

theorem φ0_join (hd : 3 ≤ d) : Join (φ0 : (Fin d → Bool) → Bool) vv := by
  unfold Join
  rw [pre_vv_false, pre_vv_true]
  have h1 : φpar (vv : Fin d → Bool) = true := by
    unfold φpar parN
    have : ∑ i : Fin d, ((vv : Fin d → Bool) i).toNat = 1 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)]
      · simp [vv]
      · intro b _ hb
        have : ¬ (b.val = 1) := fun e => hb (Fin.ext e)
        simp [vv, this]
      · simp
    simp [this]
  have h2 : φpar (uu : Fin d → Bool) = false := by
    rw [← uu_orbit hd, φpar_alt.iterate]
    have : ¬ ((2 * d - 2) % 2 = 1) := by omega
    simp [this, φpar, parN, x0]
  have h3 : ¬ ∃ k, cc^[k] (x0 : Fin d → Bool) = vv := fun ⟨k, hk⟩ => vv_not_orbit hd k hk
  have h4 : ∃ k, cc^[k] (x0 : Fin d → Bool) = uu := ⟨_, uu_orbit hd⟩
  simp [φ0, h1, h2, h3, h4]

/-! ### Lemma 18 in the form used here -/

/-- A set of words that contains `0^d` and is closed under both shifts is everything. -/
theorem closure_univ (S : Set (Fin d → Bool)) (h0 : x0 ∈ S)
    (hs : ∀ x ∈ S, ∀ s, sh x s ∈ S) (y : Fin d → Bool) : y ∈ S := by
  have hd := dpos (d := d)
  let build : ℕ → Fin d → Bool := fun k i =>
    if i.val + k < d then false else y ⟨(i.val + k - d) % d, Nat.mod_lt _ hd⟩
  have hb : ∀ k, k ≤ d → build k ∈ S := by
    intro k
    induction k with
    | zero =>
      intro _
      have : build 0 = x0 := by
        funext i; have hi := i.2; simp only [build, x0, add_zero, hi, ↓reduceIte]
      rw [this]; exact h0
    | succ k ih =>
      intro hk
      have e : build (k + 1) = sh (build k) (y ⟨k % d, Nat.mod_lt _ hd⟩) := by
        funext i
        have hi := i.2
        simp only [build, sh]
        by_cases h1 : i.val + 1 < d
        · by_cases h2 : i.val + (k + 1) < d
          · have h3 : i.val + 1 + k < d := by omega
            simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          · have h3 : ¬ (i.val + 1 + k < d) := by omega
            have e3 : i.val + 1 + k - d = i.val + (k + 1) - d := by omega
            simp only [h1, h2, h3, e3, ↓reduceDIte, ↓reduceIte]
        · have h2 : ¬ (i.val + (k + 1) < d) := by omega
          have e3 : i.val + (k + 1) - d = k := by omega
          simp only [h1, h2, e3, ↓reduceDIte, ↓reduceIte]
      rw [e]; exact hs _ (ih (by omega)) _
  have : build d = y := by
    funext i
    have h2 : ¬ (i.val + d < d) := by omega
    have e3 : (i.val + d - d) % d = i.val := by rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt i.2
    simp only [build, h2, e3, ↓reduceIte]
  rw [← this]; exact hb d le_rfl

/-! ### The extremal step -/

variable {φ : (Fin d → Bool) → Bool}

/-- `φ` complemented outside the set reachable from `0^d`. -/
noncomputable def flipOut (φ : (Fin d → Bool) → Bool) (y : Fin d → Bool) : Bool :=
  xor (φ y) (decide (¬ Reach φ x0 y))

theorem Alt.reach_cc_iff (h : Alt φ) (y : Fin d → Bool) : Reach φ x0 (cc y) ↔ Reach φ x0 y :=
  ⟨fun hr => hr.trans (h.reach_back y), fun hr => hr.tail (h.edge_cc y)⟩

theorem flipOut_alt (h : Alt φ) : Alt (flipOut φ) := by
  intro y
  unfold flipOut
  rw [h y, h.reach_cc_iff]
  cases φ y <;> simp

theorem flipOut_eq {y : Fin d → Bool} (hy : Reach φ x0 y) : flipOut φ y = φ y := by
  simp [flipOut, hy]

theorem flipOut_reach {y : Fin d → Bool} (hy : Reach φ x0 y) : Reach (flipOut φ) x0 y := by
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb he ih =>
    refine ih.tail ?_
    obtain ⟨s, rfl, hne⟩ := he
    have hc : Reach φ x0 (sh b s) := hb.tail ⟨s, rfl, hne⟩
    exact ⟨s, rfl, by rw [flipOut_eq hb, flipOut_eq hc]; exact hne⟩

theorem exists_good (hd : 3 ≤ d) :
    ∃ φ : (Fin d → Bool) → Bool, Alt φ ∧ Join φ vv ∧ ∀ y, Reach φ x0 y := by
  let P : ((Fin d → Bool) → Bool) → Prop := fun φ => Alt φ ∧ Join φ vv
  let f : ((Fin d → Bool) → Bool) → ℕ := fun φ => (Finset.univ.filter (fun y => Reach φ x0 y)).card
  have hne : (Finset.univ.filter P).Nonempty :=
    ⟨φ0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨φ0_alt, φ0_join hd⟩⟩
  obtain ⟨φ, hφ, hmax⟩ := Finset.exists_max_image _ f hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ hmax
  obtain ⟨halt, hjoin⟩ := hφ
  refine ⟨φ, halt, hjoin, ?_⟩
  by_contra hcon
  -- a word `x` reachable from `0^d` whose twin `x'` (first letter complemented) is not
  obtain ⟨x, hx, s, hxs⟩ : ∃ x, Reach φ x0 x ∧ ∃ s, ¬ Reach φ x0 (sh x s) := by
    by_contra hno
    push_neg at hno
    exact hcon (closure_univ {y | Reach φ x0 y} Relation.ReflTransGen.refl hno)
  have hx' : ¬ Reach φ x0 (pre x (!(x 0))) := by
    have e : sh x s = cc (pre x (!s)) := by rw [cc_pre]; simp
    rw [e, halt.reach_cc_iff] at hxs
    have hs0 : s = x 0 := by
      by_contra hs
      have hs1 : (!s) = x 0 := by cases s <;> cases hx0 : x 0 <;> simp_all
      rw [hs1, pre_self] at hxs
      exact hxs hx
    subst hs0
    exact hxs
  set x' := pre x (!(x 0)) with hx'def
  -- the tail of `x` is not a join
  have hnj : φ x' = !φ x := by
    by_contra hc
    have hj : Join φ x := by
      unfold Join
      have h3 := pre_self x
      cases hx0 : x 0 <;> rw [hx0] at h3 <;> simp only [hx'def, hx0, Bool.not_false,
        Bool.not_true] at hc
      · rw [h3]; cases h4 : φ (pre x true) <;> cases h5 : φ x <;> simp_all
      · rw [h3]; cases h4 : φ (pre x false) <;> cases h5 : φ x <;> simp_all
    have e2 := halt.edge_join hj (x 0)
    rw [pre_self] at e2
    have e : sh x (x 0) = cc x' := by rw [cc_pre]; simp
    rw [e] at e2
    exact hx' ((halt.reach_cc_iff x').mp (hx.tail e2))
  -- the new function
  have halt' : Alt (flipOut φ) := flipOut_alt halt
  have huu : Reach φ x0 uu := by rw [← uu_orbit hd]; exact halt.reach_iterate _ _
  have hvv : Reach φ x0 vv := by
    have e2 := halt.edge_join hjoin true
    rw [pre_vv_true] at e2
    have e : sh (vv : Fin d → Bool) true = cc vv := by
      have := cc_pre (vv : Fin d → Bool) false
      rw [pre_vv_false] at this; rw [this]; rfl
    rw [e] at e2
    exact (halt.reach_cc_iff vv).mp (huu.tail e2)
  have hjoin' : Join (flipOut φ) vv := by
    unfold Join at hjoin ⊢
    rw [pre_vv_false, pre_vv_true] at hjoin ⊢
    rw [flipOut_eq hvv, flipOut_eq huu]; exact hjoin
  have hxj : Join (flipOut φ) x := by
    unfold Join
    have h3 := pre_self x
    have e1 : flipOut φ x = φ x := flipOut_eq hx
    have e2 : flipOut φ x' = φ x := by
      simp only [flipOut, hx', not_false_eq_true, decide_true, Bool.xor_true, hnj, Bool.not_not]
    cases hx0 : x 0 <;> rw [hx0] at h3 <;> simp only [hx'def, hx0, Bool.not_false,
      Bool.not_true] at e2
    · rw [h3, e1, e2]
    · rw [h3, e1, e2]
  have hnew : Reach (flipOut φ) x0 x' := by
    have e2 := halt'.edge_join hxj (x 0)
    rw [pre_self] at e2
    have e : sh x (x 0) = cc x' := by rw [cc_pre]; simp
    rw [e] at e2
    exact (halt'.reach_cc_iff x').mp ((flipOut_reach hx).tail e2)
  have hlt : f φ < f (flipOut φ) := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x', by simp [hnew], by simp [hx']⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact flipOut_reach hy
  exact absurd (hmax (flipOut φ) ⟨halt', hjoin'⟩) (not_le.mpr hlt)

/-! ### Period 2 and the main statement -/

theorem period_two (hd : 3 ≤ d) (halt : Alt φ) (hjoin : Join φ vv) : PeriodTwo φ := by
  refine ⟨fun x l hw => closed_even hw, fun q hq => ?_⟩
  by_cases hodd : d % 2 = 1
  · -- Lemma 20: the 2-cycle `0101⋯0 ↔ 1010⋯1`
    let z : Fin d → Bool := fun i => decide (i.val % 2 = 1)
    have e : cc^[2] z = z := by
      funext i
      rw [cc_iterate]
      have hi := i.2
      by_cases h : i.val + 2 < d
      · have e : i.val + 2 = (i.val + 2) + 0 * d := by omega
        rw [e, E_add_mul _ h 0]
        simp only [z]
        have : (i.val + 2) % 2 = i.val % 2 := by omega
        simp [this]
      · have e : i.val + 2 = (i.val + 2 - d) + 1 * d := by omega
        rw [e, E_add_mul _ (by omega : i.val + 2 - d < d) 1]
        simp only [z]
        by_cases hp : i.val % 2 = 1
        · have : ¬ ((i.val + 2 - d) % 2 = 1) := by omega
          simp [hp, this]
        · have : (i.val + 2 - d) % 2 = 1 := by omega
          simp [hp, this]
    have hw := halt.walk_iterate z 2
    rw [e] at hw
    exact hq z 2 hw
  · -- Lemma 21: closed walks of lengths `2d` and `2d + 2`
    have heven : d % 2 = 0 := by omega
    have w1 : WalkN (GEdge φ) (2 * d) (x0 : Fin d → Bool) x0 := by
      have := halt.walk_iterate (x0 : Fin d → Bool) (2 * d)
      rwa [cc_iterate_two_mul] at this
    -- the join at `1^{d-2}0`
    have hj3 : Join φ a3 := by
      unfold Join at hjoin ⊢
      rw [pre_vv_false, pre_vv_true] at hjoin
      rw [pre_a3_false, pre_a3_true hd]
      have h1 : φ a2 = !φ uu := by
        rw [← a1_orbit hd, halt.iterate, ← cc_uu hd, halt]
        simp [hodd]
      have h2 : φ vv = !φ a3 := by
        rw [← a3_orbit hd, halt.iterate]
        have : (d - 1) % 2 = 1 := by omega
        simp [this]
      rw [h1, ← hjoin, h2]; simp
    have s1 : WalkN (GEdge φ) 1 (vv : Fin d → Bool) a1 := by
      have := halt.edge_join hjoin false
      rw [pre_vv_false, sh_vv_false hd] at this
      exact WalkN.single this
    have s2 : WalkN (GEdge φ) (d + 2) (a1 : Fin d → Bool) a2 := by
      have := halt.walk_iterate (a1 : Fin d → Bool) (d + 2)
      rwa [a1_orbit hd] at this
    have s3 : WalkN (GEdge φ) 1 (a2 : Fin d → Bool) (cc a3) := by
      have := halt.edge_join hj3 true
      rw [pre_a3_true hd] at this
      have e : sh (a3 : Fin d → Bool) true = cc a3 := by
        have := cc_pre (a3 : Fin d → Bool) false
        rw [pre_a3_false] at this; rw [this]; rfl
      rw [e] at this
      exact WalkN.single this
    have s4 : WalkN (GEdge φ) (d - 2) (cc (a3 : Fin d → Bool)) vv := by
      have := halt.walk_iterate (cc (a3 : Fin d → Bool)) (d - 2)
      rw [← Function.iterate_succ_apply] at this
      have e : (d - 2).succ = d - 1 := by omega
      rwa [e, a3_orbit hd] at this
    have w2 := ((s1.trans s2).trans s3).trans s4
    have e : 1 + (d + 2) + 1 + (d - 2) = 2 * d + 2 := by omega
    rw [e] at w2
    have d1 := hq _ _ w1
    have d2 := hq _ _ w2
    exact (Nat.dvd_add_right d1).mp d2

/-- **Proposition 22 for `d ≥ 3`.**  An admissible function on `{0,1}^d` exists. -/
theorem exists_admissible (d : ℕ) (hd : 3 ≤ d) :
    ∃ φ : (Fin d → Bool) → Bool, Admissible φ := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨φ, halt, hjoin, hreach⟩ := exists_good (d := d) hd
  refine ⟨φ, halt.starCond, fun x y => ?_, period_two hd halt hjoin⟩
  exact walkN_of_reach ((halt.reach_symm (hreach x)).trans (hreach y))

end HP17

#print axioms HP17.exists_admissible
