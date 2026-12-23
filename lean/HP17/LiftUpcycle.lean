import HP17.Lift

/-!
# From the Euler circuit to the upcycle (Lemmas 9 and 10, Theorem 15)

`pat e` is the partial word of length `4d` of a window `e` in track coordinates.
`admissible_gives_upcycle`: for an admissible `φ` there is a cyclic word of length `2 ^ (3 d)`
that is a universal partial cycle for the binary words of length `4d`, whose wildcards are exactly
the positions `0 mod 4`, and all of whose windows are patterns of the lift of `φ`.
-/

namespace HP17

variable {d : ℕ}

def gb (x : Fin d → Bool) (k : ℕ) : Bool := if h : k < d then x ⟨k, h⟩ else false

def bit (b : Bool) : Fin 2 := if b then 1 else 0

/-- The column of track `m` (`m = 1, 2, 3`). -/
def tr (e : Raw d) (m : ℕ) : Fin d → Bool :=
  if m = 1 then e.2.1 else if m = 2 then e.2.2.1 else e.2.2.2

def sym (e : Raw d) (m r : ℕ) : Option (Fin 2) :=
  if m = 0 then none else some (bit (gb (tr e m) r))

/-- The symbol at place `j` of the window `e`: column `j % 4`, row `j / 4`; the column of track
`m` is `(m + c) % 4`, the wildcard column is `c`. -/
def pat (e : Raw d) (j : ℕ) : Option (Fin 2) := sym e ((j + 4 - e.1.val) % 4) (j / 4)

theorem gb_adv {x y : Fin d → Bool} (h : ush y = pre x false) (r : ℕ) (hr : r + 1 < d) :
    gb y r = gb x (r + 1) := by
  have h1 : r < d := by omega
  simp only [gb, hr, h1, ↓reduceDIte]
  exact ush_eq_pre h r hr

theorem fol_phase {e f : Raw d} (h : hdv e = tl f) : f.1.val = (e.1.val + 3) % 4 := by
  obtain ⟨c, X1, X2, X3⟩ := e
  obtain ⟨c', Y1, Y2, Y3⟩ := f
  fin_cases c <;> fin_cases c' <;> simp [hdv, tl] at h ⊢

/-- Consecutive windows overlap in `4d - 1` symbols. -/
theorem pat_shift {e f : Raw d} (h : hdv e = tl f) (j : ℕ) (hj : j + 1 < 4 * d) :
    pat f j = pat e (j + 1) := by
  obtain ⟨c, X1, X2, X3⟩ := e
  obtain ⟨c', Y1, Y2, Y3⟩ := f
  fin_cases c <;> fin_cases c' <;> simp [hdv, tl] at h
  · -- phase 0 to phase 3
    obtain ⟨rfl, rfl, rfl⟩ := h
    show sym _ ((j + 4 - 3) % 4) (j / 4) = sym _ ((j + 1 + 4 - 0) % 4) ((j + 1) / 4)
    have hm : (j + 1 + 4 - 0) % 4 = (j + 4 - 3) % 4 := by omega
    rw [hm]
    rcases (by omega : (j + 4 - 3) % 4 = 0 ∨ (j + 4 - 3) % 4 = 1 ∨ (j + 4 - 3) % 4 = 2 ∨
      (j + 4 - 3) % 4 = 3) with m | m | m | m <;> rw [m]
    · simp [sym]
    all_goals
      have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
  · -- phase 1 to phase 0: track 3 advances
    obtain ⟨rfl, rfl, h3⟩ := h
    show sym _ ((j + 4 - 0) % 4) (j / 4) = sym _ ((j + 1 + 4 - 1) % 4) ((j + 1) / 4)
    have hm : (j + 1 + 4 - 1) % 4 = (j + 4 - 0) % 4 := by omega
    rw [hm]
    rcases (by omega : (j + 4 - 0) % 4 = 0 ∨ (j + 4 - 0) % 4 = 1 ∨ (j + 4 - 0) % 4 = 2 ∨
      (j + 4 - 0) % 4 = 3) with m | m | m | m <;> rw [m]
    · simp [sym]
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
    · have : (j + 1) / 4 = j / 4 + 1 := by omega
      rw [this]
      simp only [sym, tr, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
      rw [gb_adv h3.symm _ (by omega)]
  · -- phase 2 to phase 1: track 2 advances
    obtain ⟨rfl, h2, rfl⟩ := h
    show sym _ ((j + 4 - 1) % 4) (j / 4) = sym _ ((j + 1 + 4 - 2) % 4) ((j + 1) / 4)
    have hm : (j + 1 + 4 - 2) % 4 = (j + 4 - 1) % 4 := by omega
    rw [hm]
    rcases (by omega : (j + 4 - 1) % 4 = 0 ∨ (j + 4 - 1) % 4 = 1 ∨ (j + 4 - 1) % 4 = 2 ∨
      (j + 4 - 1) % 4 = 3) with m | m | m | m <;> rw [m]
    · simp [sym]
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
    · have : (j + 1) / 4 = j / 4 + 1 := by omega
      rw [this]
      simp only [sym, tr, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
      rw [gb_adv h2.symm _ (by omega)]
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
  · -- phase 3 to phase 2: track 1 advances
    obtain ⟨h1, rfl, rfl⟩ := h
    show sym _ ((j + 4 - 2) % 4) (j / 4) = sym _ ((j + 1 + 4 - 3) % 4) ((j + 1) / 4)
    have hm : (j + 1 + 4 - 3) % 4 = (j + 4 - 2) % 4 := by omega
    rw [hm]
    rcases (by omega : (j + 4 - 2) % 4 = 0 ∨ (j + 4 - 2) % 4 = 1 ∨ (j + 4 - 2) % 4 = 2 ∨
      (j + 4 - 2) % 4 = 3) with m | m | m | m <;> rw [m]
    · simp [sym]
    · have : (j + 1) / 4 = j / 4 + 1 := by omega
      rw [this]
      simp only [sym, tr, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
      rw [gb_adv h1.symm _ (by omega)]
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl
    · have : (j + 1) / 4 = j / 4 := by omega
      rw [this]; rfl

/-! ### Lemma 9: every word is covered by exactly one pattern of the lift -/

/-- Column `k` of a word of length `4d`. -/
def colw (w : Fin (4 * d) → Fin 2) (k : Fin 4) : Fin d → Bool :=
  fun r => decide (w ⟨4 * r.val + k.val, by have := r.2; have := k.2; omega⟩ = 1)

/-- The cycle `◇100◇011` is a `(4,2,1)` upcycle: every word of `{0,1}^4` is covered by exactly
one of its windows. -/
theorem B_cover : ∀ y : Fin 4 → Bool,
    ∃ c : Fin 4, goodB c (y (c + 1)) (y (c + 2)) (y (c + 3)) = true ∧
      ∀ c' : Fin 4, goodB c' (y (c' + 1)) (y (c' + 2)) (y (c' + 3)) = true → c' = c := by decide

def PatCovers (e : Raw d) (w : Fin (4 * d) → Fin 2) : Prop :=
  ∀ j : Fin (4 * d), pat e j.val = none ∨ pat e j.val = some (w j)

theorem bit_decide (a : Fin 2) : bit (decide (a = 1)) = a := by
  fin_cases a <;> simp [bit]

theorem bit_eq {b : Bool} {a : Fin 2} (h : bit b = a) : b = decide (a = 1) := by
  subst h; cases b <;> simp [bit]

theorem natCast_fin4 (c : Fin 4) {m : ℕ} (hm : m < 4) :
    (c + Fin.ofNat 4 m).val = (c.val + m) % 4 := by
  rw [Fin.val_add]
  show (c.val + m % 4) % 4 = _
  rw [Nat.mod_eq_of_lt hm]

/-- A window covering `w` has the columns of `w` as its tracks. -/
theorem tr_of_covers {e : Raw d} {w : Fin (4 * d) → Fin 2} (hc : PatCovers e w) {m : ℕ}
    (hm0 : m ≠ 0) (hm : m < 4) : tr e m = colw w (e.1 + Fin.ofNat 4 m) := by
  funext r
  have hr := r.2
  have hk := natCast_fin4 e.1 hm
  have hjlt : 4 * r.val + (e.1.val + m) % 4 < 4 * d := by omega
  have h := hc ⟨4 * r.val + (e.1.val + m) % 4, hjlt⟩
  have hc4 := e.1.2
  have e1 : (4 * r.val + (e.1.val + m) % 4 + 4 - e.1.val) % 4 = m := by omega
  have e2 : (4 * r.val + (e.1.val + m) % 4) / 4 = r.val := by omega
  simp only [pat, e1, e2, sym, hm0, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_or] at h
  have h3 : gb (tr e m) r.val = tr e m r := by simp [gb, hr]
  rw [h3] at h
  rw [bit_eq h]
  simp only [colw, hk]

theorem covers_of_tr {e : Raw d} {w : Fin (4 * d) → Fin 2}
    (h : ∀ m, m ≠ 0 → m < 4 → tr e m = colw w (e.1 + Fin.ofNat 4 m)) : PatCovers e w := by
  intro j
  have hj := j.2
  have hc4 := e.1.2
  by_cases hm0 : (j.val + 4 - e.1.val) % 4 = 0
  · left; simp [pat, sym, hm0]
  · right
    have hm : (j.val + 4 - e.1.val) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hk := natCast_fin4 e.1 hm
    have hr : j.val / 4 < d := by omega
    simp only [pat, sym, hm0, ↓reduceIte, Option.some.injEq]
    rw [h _ hm0 hm]
    simp only [gb, hr, ↓reduceDIte, colw, hk]
    have e3 : (⟨4 * (j.val / 4) + (e.1.val + (j.val + 4 - e.1.val) % 4) % 4, by omega⟩ :
        Fin (4 * d)) = j := Fin.ext (by simp only []; omega)
    rw [e3, bit_decide]

theorem cover_unique (φ : (Fin d → Bool) → Bool) (w : Fin (4 * d) → Fin 2) :
    ∃! e : LE φ, PatCovers e.1 w := by
  obtain ⟨c, hc, huniq⟩ := B_cover (fun k => φ (colw w k))
  have hgood : Good φ (c, colw w (c + 1), colw w (c + 2), colw w (c + 3)) := hc
  have htr : ∀ (e : Raw d), e = (c, colw w (c + 1), colw w (c + 2), colw w (c + 3)) →
      ∀ m, m ≠ 0 → m < 4 → tr e m = colw w (e.1 + Fin.ofNat 4 m) := by
    rintro e rfl m hm0 hm
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  refine ⟨⟨_, hgood⟩, covers_of_tr (htr _ rfl), ?_⟩
  rintro ⟨⟨c', X1, X2, X3⟩, hg⟩ hcov
  have t1 : X1 = colw w (c' + 1) := tr_of_covers hcov (m := 1) (by norm_num) (by norm_num)
  have t2 : X2 = colw w (c' + 2) := tr_of_covers hcov (m := 2) (by norm_num) (by norm_num)
  have t3 : X3 = colw w (c' + 3) := tr_of_covers hcov (m := 3) (by norm_num) (by norm_num)
  subst t1; subst t2; subst t3
  have : c' = c := huniq c' hg
  subst this
  rfl

/-! ### Lemma 10 and Theorem 15 -/

theorem pat_zero_none (e : Raw d) : pat e 0 = none ↔ e.1.val = 0 := by
  have := e.1.2
  simp only [pat, sym]
  constructor
  · intro h
    by_contra hc
    have : (0 + 4 - e.1.val) % 4 ≠ 0 := by omega
    simp [this] at h
  · intro h; simp [h]

theorem card_mult4 (d : ℕ) (i : ℤ) :
    (Finset.univ.filter (fun j : Fin (4 * d) => (4 : ℤ) ∣ i + (j : ℕ))).card = d := by
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin d)))
    (t := Finset.univ.filter (fun j : Fin (4 * d) => (4 : ℤ) ∣ i + (j : ℕ)))
    (fun r _ => (⟨4 * r.val + ((-i) % 4).toNat, by have := r.2; omega⟩ : Fin (4 * d)))
    (by
      intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)
    (by
      intro a _ b _ hab
      have := Fin.mk.inj_iff.mp hab
      exact Fin.ext (by omega))
    (by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjlt := j.2
      exact ⟨⟨j.val / 4, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only []; omega)⟩)
  rw [← h, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 15, the direction "an admissible function gives an upcycle".** -/
theorem admissible_gives_upcycle [NeZero d] {φ : (Fin d → Bool) → Bool} (h : Admissible φ) :
    ∃ u : ℤ → Option (Fin 2), IsUpcycle (4 * d) 2 (2 ^ (3 * d)) u ∧
      (∀ k : ℤ, u k = none ↔ (4 : ℤ) ∣ k) ∧
      (∀ i : ℤ, ∃ e : LE φ, ∀ j : ℕ, j < 4 * d → u (i + j) = pat e.1 j) := by
  obtain ⟨M, P0, hM, hper0, hfol0, hsur0, hinj0⟩ := lift_cycle h
  -- start the enumeration at a window of phase 0
  obtain ⟨e0, he0, -⟩ := to_zero h.1 _ (P0 0) rfl
  obtain ⟨i0, -, hi0⟩ := hsur0 e0
  let P : ℕ → LE φ := fun i => P0 (i0 + i)
  have hper : ∀ i, P (i + M) = P i := fun i => by
    show P0 (i0 + (i + M)) = P0 (i0 + i); rw [← add_assoc, hper0]
  have hfol : ∀ i, hdv (P i).1 = tl (P (i + 1)).1 := fun i => hfol0 (i0 + i)
  have hmul0 : ∀ i k, P0 (i + k * M) = P0 i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper0, ih]
  have hmod0 : ∀ i, P0 i = P0 (i % M) := fun i => by
    conv_lhs => rw [← Nat.mod_add_div i M, mul_comm]
    exact hmul0 _ _
  have hmod : ∀ i, P i = P (i % M) := by
    intro i
    show P0 (i0 + i) = P0 (i0 + i % M)
    rw [hmod0 (i0 + i), hmod0 (i0 + i % M)]
    congr 1
    exact (Nat.add_mod_mod i0 i M).symm
  have hinj : ∀ a < M, ∀ b < M, P a = P b → a = b := by
    intro a ha b hb hab
    have h1 : P0 ((i0 + a) % M) = P0 ((i0 + b) % M) := by rw [← hmod0, ← hmod0]; exact hab
    have h2 := hinj0 _ (Nat.mod_lt _ hM) _ (Nat.mod_lt _ hM) h1
    have h3 : a ≡ b [MOD M] := Nat.ModEq.add_left_cancel' i0 h2
    have h4 : a % M = b % M := h3
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h4
  have hcard : Fintype.card (LE φ) = M := by
    have hb : Function.Bijective (fun a : Fin M => P0 a.val) := by
      refine ⟨fun a b hab => Fin.ext (hinj0 _ a.2 _ b.2 hab), fun e => ?_⟩
      obtain ⟨i, hi, rfl⟩ := hsur0 e
      exact ⟨⟨i, hi⟩, rfl⟩
    rw [← Fintype.card_of_bijective hb, Fintype.card_fin]
  have hsur : ∀ e, ∃ a < M, P a = e := by
    have hb : Function.Bijective (fun a : Fin M => P a.val) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b hab => Fin.ext (hinj _ a.2 _ b.2 hab), by rw [Fintype.card_fin, hcard]⟩
    intro e
    obtain ⟨a, rfl⟩ := hb.2 e
    exact ⟨a.val, a.2, rfl⟩
  -- phases
  have hph : ∀ i, (P i).1.1.val = (3 * i) % 4 := by
    intro i
    induction i with
    | zero => show (P0 (i0 + 0)).1.1.val = _; rw [add_zero, hi0, he0]
    | succ i ih => rw [fol_phase (hfol i), ih]; omega
  have h4M : M % 4 = 0 := by
    have h1 := hph M
    have h2 : P M = P 0 := by have := hper 0; rwa [zero_add] at this
    rw [h2, hph 0] at h1
    omega
  -- windows
  have hiter : ∀ i k j, j + k < 4 * d → pat (P (i + k)).1 j = pat (P i).1 (j + k) := by
    intro i k
    induction k with
    | zero => intro j _; rfl
    | succ k ih =>
      intro j hj
      rw [show i + (k + 1) = (i + k) + 1 by ring, pat_shift (hfol (i + k)) j (by omega),
        ih (j + 1) (by omega)]
      congr 1; ring
  let u : ℤ → Option (Fin 2) := fun k => pat (P (k % M).toNat).1 0
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hwin : ∀ (i : ℤ) (j : ℕ), j < 4 * d → u (i + j) = pat (P (i % M).toNat).1 j := by
    intro i j hj
    have h0 := Int.emod_nonneg i hM'.ne'
    have e1 : ((i + j) % M).toNat = ((i % M).toNat + j) % M := by
      have : (((i % M).toNat + j) % M : ℕ) = ((i + j) % (M : ℤ)) := by
        rw [Int.natCast_mod, Nat.cast_add, Int.toNat_of_nonneg h0, Int.emod_add_emod]
      omega
    show pat (P ((i + j) % M).toNat).1 0 = _
    rw [e1, ← hmod, hiter _ j 0 (by omega)]
    simp
  have hcov : ∀ (i : ℤ) (w : Fin (4 * d) → Fin 2),
      Covers u (4 * d) i w ↔ PatCovers (P (i % M).toNat).1 w := by
    intro i w
    unfold Covers PatCovers
    refine forall_congr' fun j => ?_
    rw [hwin i j.val j.2]
  have hup : IsUpcycle (4 * d) 2 M u := by
    refine ⟨hM, fun i => ?_, fun w => ?_⟩
    · show pat (P ((i + M) % M).toNat).1 0 = pat (P (i % M).toNat).1 0
      rw [Int.add_emod_right]
    · obtain ⟨e, he, huniq⟩ := cover_unique φ w
      obtain ⟨a, ha, rfl⟩ := hsur e
      have hidx : ∀ q : Fin M, (((q : ℕ) : ℤ) % M).toNat = q.val := by
        intro q; have := q.2
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
      refine ⟨⟨a, ha⟩, ?_, ?_⟩
      · show Covers u (4 * d) ((a : ℕ) : ℤ) w
        rw [hcov, hidx ⟨a, ha⟩]; exact he
      · intro q hq
        have hq' : Covers u (4 * d) ((q : ℕ) : ℤ) w := hq
        rw [hcov, hidx q] at hq'
        exact Fin.ext (hinj _ q.2 _ ha (huniq _ hq'))
  have hwild : ∀ k : ℤ, u k = none ↔ (4 : ℤ) ∣ k := by
    intro k
    show pat (P (k % M).toNat).1 0 = none ↔ _
    rw [pat_zero_none, hph]
    have h0 := Int.emod_nonneg k hM'.ne'
    have h4 : (4 : ℤ) ∣ M := by omega
    have h5 := Int.emod_emod_of_dvd k h4
    omega
  have hlen : M = 2 ^ (3 * d) := by
    have hd : ∀ i : ℤ, wildcards u (4 * d) i = d := by
      intro i
      unfold wildcards
      simp only [hwild]
      exact card_mult4 d i
    have := hup.length_mul hd
    have e : 2 ^ (4 * d) = 2 ^ (3 * d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    rw [e] at this
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  refine ⟨u, hlen ▸ hup, hwild, fun i => ⟨P (i % M).toNat, fun j hj => hwin i j hj⟩⟩

end HP17
