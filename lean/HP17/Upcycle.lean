import Mathlib

/-!
# Universal partial cycles: definition and basic facts

A cyclic partial word of length `L` over the alphabet `Fin a` is an `L`-periodic map
`u : ℤ → Option (Fin a)`; `none` is the wildcard.  `IsUpcycle n a L u` is the definition of the
introduction of the paper: every word of length `n` is covered by exactly one of the `L` windows.
-/

namespace HP17

/-- The window of `u` at `i` covers the word `w`. -/
def Covers {a : ℕ} (u : ℤ → Option (Fin a)) (n : ℕ) (i : ℤ) (w : Fin n → Fin a) : Prop :=
  ∀ j : Fin n, u (i + (j : ℕ)) = none ∨ u (i + (j : ℕ)) = some (w j)

/-- `u` is a universal partial cycle of length `L` for the words of length `n` over `Fin a`. -/
structure IsUpcycle (n a L : ℕ) (u : ℤ → Option (Fin a)) : Prop where
  pos : 0 < L
  periodic : ∀ i : ℤ, u (i + L) = u i
  cover : ∀ w : Fin n → Fin a, ∃! i : Fin L, Covers u n ((i : ℕ) : ℤ) w

/-- Number of wildcards in the window at `i`. -/
def wildcards {a : ℕ} (u : ℤ → Option (Fin a)) (n : ℕ) (i : ℤ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => u (i + (j : ℕ)) = none)).card

/-- Coverage of a word given as a function on `ℕ` (only its first `n` values matter). -/
def CoversN {a : ℕ} (u : ℤ → Option (Fin a)) (n : ℕ) (i : ℤ) (w : ℕ → Fin a) : Prop :=
  ∀ j : ℕ, j < n → u (i + j) = none ∨ u (i + j) = some (w j)

variable {n a L : ℕ} {u : ℤ → Option (Fin a)}

theorem IsUpcycle.periodic_mul (h : IsUpcycle n a L u) (i k : ℤ) : u (i + k * L) = u i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + ((k : ℤ) + 1) * L = (i + k * L) + L by ring, h.periodic, ih]
  | pred k ih =>
    rw [← h.periodic (i + (-(k : ℤ) - 1) * L)]
    rw [show i + (-(k : ℤ) - 1) * L + L = i + -(k : ℤ) * L by ring, ih]

theorem IsUpcycle.eq_of_dvd (h : IsUpcycle n a L u) {x y : ℤ} (hd : (L : ℤ) ∣ x - y) :
    u x = u y := by
  obtain ⟨k, hk⟩ := hd
  have : x = y + k * L := by linarith [mul_comm (L : ℤ) k]
  rw [this, h.periodic_mul]

theorem coversN_iff (i : ℤ) (w : ℕ → Fin a) :
    CoversN u n i w ↔ Covers u n i (fun j : Fin n => w j) := by
  constructor
  · intro h j; exact h j j.2
  · intro h j hj; exact h ⟨j, hj⟩

/-- Two windows of an upcycle that cover a common word are the same window. -/
theorem IsUpcycle.dvd_of_common (h : IsUpcycle n a L u) {x y : ℤ} {w : ℕ → Fin a}
    (hx : CoversN u n x w) (hy : CoversN u n y w) : (L : ℤ) ∣ x - y := by
  have hL : (0 : ℤ) < L := by exact_mod_cast h.pos
  have key : ∀ z : ℤ, CoversN u n z w →
      Covers u n (((⟨(z % L).toNat, by
        have := Int.emod_lt_of_pos z hL; have := Int.emod_nonneg z hL.ne'; omega⟩ : Fin L) : ℕ) : ℤ)
        (fun j : Fin n => w j) := by
    intro z hz j
    have h0 := Int.emod_nonneg z hL.ne'
    have e : u ((((z % L).toNat : ℕ) : ℤ) + (j : ℕ)) = u (z + (j : ℕ)) := by
      apply h.eq_of_dvd
      rw [Int.toNat_of_nonneg h0]
      have : z % L + (j : ℕ) - (z + (j : ℕ)) = -(L * (z / L)) := by
        have := Int.emod_add_mul_ediv z L; linarith
      rw [this]; exact (dvd_mul_right _ _).neg_right
    show u ((((z % L).toNat : ℕ) : ℤ) + (j : ℕ)) = none ∨ _
    rw [e]; exact hz j j.2
  obtain ⟨i, -, hu⟩ := h.cover (fun j : Fin n => w j)
  have e1 := hu _ (key x hx)
  have e2 := hu _ (key y hy)
  have e3 : (x % L).toNat = (y % L).toNat := by
    have := e1.trans e2.symm; exact Fin.mk.inj_iff.mp this
  have h1 := Int.emod_nonneg x hL.ne'
  have h2 := Int.emod_nonneg y hL.ne'
  have e4 : x % L = y % L := by omega
  exact Int.ModEq.dvd (show y ≡ x [ZMOD L] from e4.symm) |> fun t => by
    simpa using t

/-- Lemma 14 of Chen, Kitaev, Mütze and Sun: the wildcards of an upcycle are `n`-periodic. -/
theorem IsUpcycle.none_add (h : IsUpcycle n a L u) (ha : 2 ≤ a) (hn : 0 < n) {k : ℤ}
    (hk : u k = none) : u (k + n) = none := by
  by_contra hc
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hc
  have ha0 : 0 < a := by omega
  -- a letter different from `c`
  obtain ⟨c', hc'⟩ : ∃ c' : Fin a, c' ≠ c := by
    by_cases h0 : c = ⟨0, ha0⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, ha0⟩, fun e => h0 e.symm⟩
  let z : Fin a := ⟨0, ha0⟩
  -- the word `w`: the letters of the window at `k+1`, with last letter `c'`
  let w : ℕ → Fin a := fun j => if j + 1 < n then (u (k + 1 + j)).getD z else c'
  obtain ⟨q, hq, -⟩ := h.cover (fun j : Fin n => w j)
  have hq' : CoversN u n ((q : ℕ) : ℤ) w := (coversN_iff _ _).mpr hq
  -- the word `w2`: a first letter, then `w`
  let w2 : ℕ → Fin a := fun j => if j = 0 then (u (((q : ℕ) : ℤ) - 1)).getD z else w (j - 1)
  have c1 : CoversN u n (((q : ℕ) : ℤ) - 1) w2 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [w2, ite_true, Nat.cast_zero, add_zero]
      cases hh : u (((q : ℕ) : ℤ) - 1) <;> simp
    · have := hq' (j - 1) (by omega)
      have e : ((q : ℕ) : ℤ) - 1 + (j : ℤ) = ((q : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ) := by
        have : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [this]; ring
      simp only [w2, hj0, ↓reduceIte]; rw [e]; exact this
  have c2 : CoversN u n k w2 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; left; simpa using hk
    · have e : k + (j : ℤ) = k + 1 + ((j - 1 : ℕ) : ℤ) := by
        have : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [this]; ring
      have hp : j - 1 + 1 < n := by omega
      simp only [w2, w, hj0, hp, ↓reduceIte]
      rw [e]
      cases hh : u (k + 1 + ((j - 1 : ℕ) : ℤ)) <;> simp
  have hd := h.dvd_of_common c1 c2
  have e : u (((q : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ)) = u (k + n) := by
    apply h.eq_of_dvd
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [this]
    have : ((q : ℕ) : ℤ) + ((n : ℤ) - 1) - (k + n) = ((q : ℕ) : ℤ) - 1 - k := by ring
    rw [this]; exact hd
  have := hq' (n - 1) (by omega)
  rw [e, hc] at this
  rcases this with h1 | h1
  · exact Option.some_ne_none _ h1
  · have hp : ¬ (n - 1 + 1 < n) := by omega
    have : w (n - 1) = c' := by simp only [w, hp, ↓reduceIte]
    rw [this] at h1; exact hc' (Option.some.inj h1).symm

theorem IsUpcycle.none_add_mul (h : IsUpcycle n a L u) (ha : 2 ≤ a) (hn : 0 < n) {k : ℤ}
    (hk : u k = none) (m : ℕ) : u (k + m * n) = none := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    have := h.none_add ha hn ih
    rwa [show k + (m : ℤ) * n + n = k + ((m + 1 : ℕ) : ℤ) * n by push_cast; ring] at this

theorem IsUpcycle.none_add_iff (h : IsUpcycle n a L u) (ha : 2 ≤ a) (hn : 0 < n) (k : ℤ) :
    u (k + n) = none ↔ u k = none := by
  refine ⟨fun hk => ?_, h.none_add ha hn⟩
  have h1 := h.none_add_mul ha hn hk (L - 1)
  have hL := h.pos
  have e : k + n + ((L - 1 : ℕ) : ℤ) * n = k + (n : ℤ) * L := by
    have : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
    rw [this]; ring
  rw [e, h.periodic_mul] at h1; exact h1

theorem IsUpcycle.none_add_zmul_iff (h : IsUpcycle n a L u) (ha : 2 ≤ a) (hn : 0 < n)
    (k m : ℤ) : u (k + m * n) = none ↔ u k = none := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show k + ((m : ℤ) + 1) * n = (k + m * n) + n by ring, h.none_add_iff ha hn, ih]
  | pred m ih =>
    rw [← h.none_add_iff ha hn (k + (-(m : ℤ) - 1) * n)]
    rw [show k + (-(m : ℤ) - 1) * n + n = k + -(m : ℤ) * n by ring, ih]

/-- The wildcard positions are a union of residue classes modulo `n`. -/
theorem IsUpcycle.none_iff_emod (h : IsUpcycle n a L u) (ha : 2 ≤ a) (hn : 0 < n) (i x : ℤ) :
    u (i + x) = none ↔ u (i + x % n) = none := by
  have := h.none_add_zmul_iff ha hn (i + x % n) (x / n)
  rw [← this]
  have e : i + x % n + x / n * n = i + x := by
    have := Int.emod_add_mul_ediv x n; linarith [mul_comm (x / n) (n : ℤ)]
  rw [e]

/-! ### Counting -/

theorem prod_ite_pow (a : ℕ) : ∀ (n : ℕ) (p : Fin n → Prop) [DecidablePred p],
    (∏ j : Fin n, (if p j then a else 1)) = a ^ (Finset.univ.filter p).card := by
  intro n p _
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The words covered by the window at `i`, as a finset. -/
noncomputable def coveredSet (u : ℤ → Option (Fin a)) (n : ℕ) (i : ℤ) : Finset (Fin n → Fin a) :=
  Fintype.piFinset (fun j : Fin n =>
    match u (i + (j : ℕ)) with
    | none => Finset.univ
    | some c => {c})

theorem mem_coveredSet (i : ℤ) (w : Fin n → Fin a) : w ∈ coveredSet u n i ↔ Covers u n i w := by
  unfold coveredSet Covers
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  cases hh : u (i + (j : ℕ)) with
  | none => simp
  | some c => simp [eq_comm]

theorem card_coveredSet (i : ℤ) : (coveredSet u n i).card = a ^ wildcards u n i := by
  unfold coveredSet wildcards
  rw [Fintype.card_piFinset, ← prod_ite_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hh : u (i + (j : ℕ)) with
  | none => simp
  | some c => simp

/-- An upcycle in which every window has `d` wildcards has `L * a ^ d = a ^ n`. -/
theorem IsUpcycle.length_mul (h : IsUpcycle n a L u) {d : ℕ}
    (hd : ∀ i : ℤ, wildcards u n i = d) : L * a ^ d = a ^ n := by
  classical
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin L)), ∀ j ∈ (Finset.univ : Finset (Fin L)), i ≠ j →
      Disjoint (coveredSet u n ((i : ℕ) : ℤ)) (coveredSet u n ((j : ℕ) : ℤ)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w hi hj
    rw [mem_coveredSet] at hi hj
    obtain ⟨q, -, hu⟩ := h.cover w
    exact hij ((hu i hi).trans (hu j hj).symm)
  have hun : (Finset.univ : Finset (Fin L)).biUnion (fun i => coveredSet u n ((i : ℕ) : ℤ))
      = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨q, hq, -⟩ := h.cover w
    exact ⟨q, (mem_coveredSet _ _).mpr hq⟩
  have := Finset.card_biUnion hdisj
  rw [hun] at this
  simp only [card_coveredSet, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Fintype.card_pi, Finset.prod_const] at this
  exact this.symm

/-- The windows at `i` and `j` have different letters at a common place. -/
def Clash (u : ℤ → Option (Fin a)) (n : ℕ) (i j : ℤ) : Prop :=
  ∃ t : ℕ, t < n ∧ ∃ c c' : Fin a, u (i + t) = some c ∧ u (j + t) = some c' ∧ c ≠ c'

/-- Section 2 of the paper: a cyclic partial word of length `L` with `d` wildcards in every window
and `L * a ^ d = a ^ n` is an upcycle as soon as no word is covered twice. -/
theorem isUpcycle_of_clash {d : ℕ} (hL : 0 < L) (hper : ∀ i : ℤ, u (i + L) = u i)
    (hd : ∀ i : Fin L, wildcards u n ((i : ℕ) : ℤ) = d) (hcard : L * a ^ d = a ^ n)
    (hcl : ∀ i j : Fin L, i ≠ j → Clash u n ((i : ℕ) : ℤ) ((j : ℕ) : ℤ)) : IsUpcycle n a L u := by
  classical
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin L)), ∀ j ∈ (Finset.univ : Finset (Fin L)), i ≠ j →
      Disjoint (coveredSet u n ((i : ℕ) : ℤ)) (coveredSet u n ((j : ℕ) : ℤ)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w hi hj
    rw [mem_coveredSet] at hi hj
    obtain ⟨t, ht, c, c', h1, h2, hne⟩ := hcl i j hij
    have a1 := hi ⟨t, ht⟩
    have a2 := hj ⟨t, ht⟩
    simp only [h1, h2] at a1 a2
    simp at a1 a2
    exact hne (a1.trans a2.symm)
  have hcardU : ((Finset.univ : Finset (Fin L)).biUnion
      (fun i => coveredSet u n ((i : ℕ) : ℤ))).card = Fintype.card (Fin n → Fin a) := by
    rw [Finset.card_biUnion hdisj]
    simp only [card_coveredSet, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Fintype.card_pi, Finset.prod_const]
    exact hcard
  have hun := Finset.eq_univ_of_card _ hcardU
  refine ⟨hL, hper, fun w => ?_⟩
  have hw : w ∈ (Finset.univ : Finset (Fin L)).biUnion
      (fun i => coveredSet u n ((i : ℕ) : ℤ)) := by rw [hun]; exact Finset.mem_univ _
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hw
  refine ⟨i, (mem_coveredSet _ _).mp hi, fun j hj => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj j (Finset.mem_univ _) i (Finset.mem_univ _) hne)
    ((mem_coveredSet _ _).mpr hj) hi

end HP17
