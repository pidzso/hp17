import HP17.Upcycle

/-!
# The (12,2,3) upcycle of Example 24

`exampleWord` is the content of `words/example_12_2_3.txt` (512 symbols, `*` is the wildcard).
`W` packs it into a natural number, two bits per symbol (`*` is 2); `W_eq` checks the packing.
-/

namespace HP17

def exampleWord : String :=
  "*100*000*000*011*100*000*100*011*000*000*100*111*100*001*000*010*100*001*001*011*100*001*100*010*000*001*100*110*100*001*101*011*000*001*101*111*100*010*010*011*100*010*100*101*100*010*110*011*000*010*110*111*100*011*001*001*100*011*010*010*100*011*011*011*100*011*100*100*100*011*101*001*000*011*101*101*100*011*110*010*000*011*110*110*100*011*111*011*100*101*101*011*100*110*110*011*100*111*101*001*100*111*110*011*001*011*110*011*101*011*110*111*101*011*010*011*101*111*110*010*100*111*111*011*000*011*111*111"

def W : ℕ := 60628035818470633980484665403772751013498741970866432346557015140097575279620542981858015229020184404165843031062215177531787458805278652962563615305991309116940592409743942923300555003361183040912644269075288055013814083300726411385625015653663425568977533668437149167412530903132850422492011805386286957062

/-- Two bits per symbol: `0`, `1`, and `2` for the wildcard. -/
def encode (s : String) : ℕ :=
  s.toList.foldr (fun c acc => (if c = '*' then 2 else if c = '1' then 1 else 0) + 4 * acc) 0

theorem exampleWord_length : exampleWord.length = 512 := by decide +kernel

theorem W_eq : W = encode exampleWord := by decide +kernel

/-- The cyclic word of Example 24. -/
def ex24 (k : ℤ) : Option (Fin 2) :=
  if W.testBit (2 * (k % 512).toNat + 1) then none
  else some (if W.testBit (2 * (k % 512).toNat) then 1 else 0)

def isWild (m : ℕ) : Bool := W.testBit (2 * (m % 512) + 1)
def bitAt (m : ℕ) : Bool := W.testBit (2 * (m % 512))

def clashB (i j : ℕ) : Bool :=
  (List.range 12).any fun t =>
    !isWild (i + t) && !isWild (j + t) && (bitAt (i + t) != bitAt (j + t))

def checkPairs : Bool :=
  (List.range 512).all fun j => (List.range j).all fun i => clashB i j

def checkWild : Bool :=
  (List.range 512).all fun m => isWild m == decide (m % 4 = 0)

theorem checkPairs_ok : checkPairs = true := by decide +kernel
theorem checkWild_ok : checkWild = true := by decide +kernel

theorem ex24_nat (m : ℕ) : ex24 (m : ℤ) =
    if isWild m then none else some (if bitAt m then 1 else 0) := by
  have : ((m : ℤ) % 512).toNat = m % 512 := by omega
  unfold ex24 isWild bitAt
  rw [this]

theorem ex24_periodic (k : ℤ) : ex24 (k + (512 : ℕ)) = ex24 k := by
  simp [ex24]

theorem isWild_iff (m : ℕ) : isWild m = true ↔ m % 4 = 0 := by
  have h := checkWild_ok
  simp only [checkWild, List.all_eq_true, List.mem_range] at h
  have h1 := h (m % 512) (Nat.mod_lt _ (by norm_num))
  have e : isWild m = isWild (m % 512) := by simp [isWild]
  rw [e]
  have : (m % 512) % 4 = m % 4 := by omega
  simp only [beq_iff_eq] at h1
  rw [h1, decide_eq_true_iff, this]

/-- The wildcards of the word are exactly the positions `0 mod 4`. -/
theorem ex24_none_iff (k : ℤ) : ex24 k = none ↔ (4 : ℤ) ∣ k := by
  have h := isWild_iff (k % 512).toNat
  have e : ex24 k = ex24 (((k % 512).toNat : ℕ) : ℤ) := by
    simp only [ex24]
    have : (((k % 512).toNat : ℕ) : ℤ) % 512 = k % 512 := by omega
    rw [this]
  rw [e, ex24_nat]
  constructor
  · intro hh
    by_cases hw : isWild (k % 512).toNat = true
    · have := h.mp hw; omega
    · simp [hw] at hh
  · intro hh
    have : isWild (k % 512).toNat = true := h.mpr (by omega)
    simp [this]

theorem ex24_wildcards (i : ℤ) : wildcards ex24 12 i = 3 := by
  have key : ∀ r : Fin 4,
      (Finset.univ.filter (fun j : Fin 12 => ((r : ℕ) + (j : ℕ)) % 4 = 0)).card = 3 := by decide
  unfold wildcards
  simp only [ex24_none_iff]
  have hr : (i % 4).toNat < 4 := by omega
  have : (Finset.univ.filter (fun j : Fin 12 => (4 : ℤ) ∣ i + (j : ℕ)))
      = Finset.univ.filter (fun j : Fin 12 => ((i % 4).toNat + (j : ℕ)) % 4 = 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [this]; exact key ⟨(i % 4).toNat, hr⟩

theorem clash_of_clashB {i j : ℕ} (h : clashB i j = true) : Clash ex24 12 (i : ℤ) (j : ℤ) := by
  simp only [clashB, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne] at h
  obtain ⟨t, ht, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨t, ht, if bitAt (i + t) then 1 else 0, if bitAt (j + t) then 1 else 0, ?_, ?_, ?_⟩
  · have := ex24_nat (i + t); push_cast at this; rw [this, h1]; rfl
  · have := ex24_nat (j + t); push_cast at this; rw [this, h2]; rfl
  · cases hi : bitAt (i + t) <;> cases hj : bitAt (j + t) <;> simp_all

theorem Clash.symm' {a n : ℕ} {u : ℤ → Option (Fin a)} {i j : ℤ} (h : Clash u n i j) :
    Clash u n j i := by
  obtain ⟨t, ht, c, c', h1, h2, hne⟩ := h
  exact ⟨t, ht, c', c, h2, h1, hne.symm⟩

/-- **Example 24.** The printed word is a universal partial cycle for the binary words of
length 12, of length 512. -/
theorem ex24_isUpcycle : IsUpcycle 12 2 512 ex24 := by
  refine isUpcycle_of_clash (d := 3) (by norm_num) ex24_periodic (fun i => ex24_wildcards _)
    (by norm_num) ?_
  have h := checkPairs_ok
  simp only [checkPairs, List.all_eq_true, List.mem_range] at h
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with hlt | hlt
  · exact clash_of_clashB (h j j.2 i hlt)
  · exact (clash_of_clashB (h i i.2 j hlt)).symm'

end HP17

#print axioms HP17.ex24_isUpcycle
#print axioms HP17.ex24_none_iff
#print axioms HP17.W_eq
