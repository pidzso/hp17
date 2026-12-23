import HP17.Upcycle

/-!
# A verified checker for the anchored-tree certificates of Theorem B

`checkAll n d look cap` walks every anchored tree of Section 5 (all frames with `d` wildcards,
positions filled right, left, right, ...; a letter is an old label or the next new one), treats a
node for which `look` returns a witness as a leaf and tests the witness against (C) or (W), and
expands every other node.  `tree_sound` proves: if `checkAll n d look cap = true` and
`cap ≤ 2 ^ (n - d)`, there is no upcycle with window length `n` and `d` wildcards per window over
any alphabet with at least two letters.  The function `look` is arbitrary: a wrong witness can
only make the check fail.
-/

namespace HP17
namespace Tree

/-- A symbol of a state: `none` is the wildcard, `some ℓ` the label `ℓ`. -/
abbrev Sym := Option ℕ

def sym (s : List Sym) (k : ℕ) : Sym := (s[k]?).getD none

inductive Wit where
  | C (i j : ℤ)
  | W (w : List ℕ) (b : List ℤ)

def agreeB : Sym → Sym → Bool
  | some x, some y => x == y
  | _, _ => true

/-- The symbol is a wildcard or the label `l`. -/
def fitsB : Sym → ℕ → Bool
  | none, _ => true
  | some x, l => x == l

def coversB (n : ℕ) (s : List Sym) (i : ℕ) (w : List ℕ) : Bool :=
  (List.range n).all fun t => fitsB (sym s (i + t)) (w.getD t 0)

/-- Test (C): the complete windows at indices `i ≠ j` agree wherever both have a letter. -/
def checkC (n : ℕ) (s : List Sym) (i j : ℕ) : Bool :=
  i != j && decide (i + n ≤ s.length) && decide (j + n ≤ s.length) &&
    (List.range n).all fun t => agreeB (sym s (i + t)) (sym s (j + t))

/-- Test (W): `w` uses labels below `K`, no complete window covers `w`, and for every class `r`
the complete window at index `b r` agrees with `w` at the letter places of class `r`. -/
def checkW (n : ℕ) (F : List Bool) (K : ℕ) (s : List Sym) (w : List ℕ) (b : List ℕ) : Bool :=
  w.length == n && w.all (fun l => decide (l < K)) &&
    (List.range (s.length + 1 - n)).all (fun i => !coversB n s i w) &&
    (List.range n).all fun r =>
      decide (b.getD r 0 + n ≤ s.length) &&
        (List.range n).all fun t =>
          F.getD ((r + t) % n) false || fitsB (sym s (b.getD r 0 + t)) (w.getD t 0)

def checkLeaf (n : ℕ) (F : List Bool) (cap K : ℕ) (lo : ℤ) (s : List Sym) : Wit → Bool
  | .C i j => decide (s.length ≤ cap) && decide (lo ≤ i) && decide (lo ≤ j) &&
      checkC n s (i - lo).toNat (j - lo).toNat
  | .W w b => decide (s.length ≤ cap) && b.all (fun x => decide (lo ≤ x)) &&
      checkW n F K s w (b.map fun x => (x - lo).toNat)

/-- The walk of one tree.  `K` is the number of labels in use, `right` the side filled next. -/
def walk (n : ℕ) (F : List Bool) (look : List Bool → ℤ → List Sym → Option Wit) (cap : ℕ) :
    ℕ → ℤ → List Sym → ℕ → Bool → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, lo, s, K, right =>
    let p : ℤ := if right then lo + s.length else lo - 1
    let opts : List Sym :=
      if F.getD (p % n).toNat false then [none] else (List.range (K + 1)).map some
    opts.all fun c =>
      let s2 := if right then s ++ [c] else c :: s
      let lo2 := if right then lo else lo - 1
      let K2 := if c = some K then K + 1 else K
      match look F lo2 s2 with
      | some wit => checkLeaf n F cap K2 lo2 s2 wit
      | none => walk n F look cap fuel lo2 s2 K2 (!right)

def allFrames : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allFrames k).flatMap fun l => [false :: l, true :: l]

def rootState (F : List Bool) : List Sym := F.map fun b => if b then none else some 0

def checkAll (n d : ℕ) (look : List Bool → ℤ → List Sym → Option Wit) (cap : ℕ) : Bool :=
  (allFrames n).all fun F =>
    F.count true != d || walk n F look cap (cap + 1) 0 (rootState F) 1 true

/-! ### Soundness -/

variable {n a L : ℕ} {u : ℤ → Option (Fin a)}

/-- The state `s` with left end `lo` shows `u` around the anchor at `i0`; `ρ` names the labels. -/
def Real (u : ℤ → Option (Fin a)) (i0 : ℤ) (ρ : ℕ → Fin a) (K : ℕ) (lo : ℤ) (s : List Sym) :
    Prop :=
  ∀ k : ℕ, k < s.length →
    (sym s k = none → u (i0 + lo + k) = none) ∧
    (∀ l, sym s k = some l → l < K ∧ u (i0 + lo + k) = some (ρ l))

theorem sym_append_lt (s : List Sym) (c : Sym) {k : ℕ} (h : k < s.length) :
    sym (s ++ [c]) k = sym s k := by
  simp [sym, List.getElem?_append_left h]

theorem sym_append_len (s : List Sym) (c : Sym) : sym (s ++ [c]) s.length = c := by
  simp [sym]

theorem sym_cons_zero (s : List Sym) (c : Sym) : sym (c :: s) 0 = c := by simp [sym]

theorem sym_cons_succ (s : List Sym) (c : Sym) (k : ℕ) : sym (c :: s) (k + 1) = sym s k := by
  simp [sym]

theorem Real.mono {i0 : ℤ} {ρ ρ' : ℕ → Fin a} {K K' : ℕ} {lo : ℤ} {s : List Sym}
    (h : Real u i0 ρ K lo s) (hK : K ≤ K') (hρ : ∀ l < K, ρ' l = ρ l) : Real u i0 ρ' K' lo s := by
  intro k hk
  refine ⟨(h k hk).1, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := (h k hk).2 l hl
  exact ⟨lt_of_lt_of_le h1 hK, by rw [hρ l h1]; exact h2⟩

theorem Real.extend {i0 : ℤ} {ρ : ℕ → Fin a} {K : ℕ} {lo : ℤ} {s : List Sym}
    (h : Real u i0 ρ K lo s) (right : Bool) (c : Sym)
    (hc : (c = none → u (i0 + (if right then lo + s.length else lo - 1)) = none) ∧
      (∀ l, c = some l → l < K ∧
        u (i0 + (if right then lo + s.length else lo - 1)) = some (ρ l))) :
    Real u i0 ρ K (if right then lo else lo - 1) (if right then s ++ [c] else c :: s) := by
  cases right with
  | true =>
    simp only [ite_true] at hc ⊢
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hk' : k < s.length
    · rw [sym_append_lt s c hk']; exact h k hk'
    · have : k = s.length := by omega
      subst this
      rw [sym_append_len, show i0 + lo + (s.length : ℤ) = i0 + (lo + s.length) by ring]
      exact hc
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hc ⊢
    intro k hk
    cases k with
    | zero =>
      rw [sym_cons_zero]
      rw [show i0 + (lo - 1) + ((0 : ℕ) : ℤ) = i0 + (lo - 1) by simp]
      exact hc
    | succ k =>
      rw [sym_cons_succ]
      rw [show i0 + (lo - 1) + ((k + 1 : ℕ) : ℤ) = i0 + lo + k by push_cast; ring]
      exact h k (by simpa using hk)

/-- Data common to the soundness lemmas. -/
structure Ctx (n a L : ℕ) (u : ℤ → Option (Fin a)) (i0 : ℤ) (F : List Bool) (cap : ℕ) : Prop where
  up : IsUpcycle n a L u
  hn : 0 < n
  hcap : cap ≤ L
  frame : ∀ x : ℤ, u (i0 + x) = none ↔ F.getD (x % n).toNat false = true

theorem real_letter {i0 : ℤ} {ρ : ℕ → Fin a} {K : ℕ} {lo : ℤ} {s : List Sym}
    (h : Real u i0 ρ K lo s) {k : ℕ} (hk : k < s.length) {c : Fin a}
    (hu : u (i0 + lo + k) = some c) : ∃ l, sym s k = some l ∧ l < K ∧ c = ρ l := by
  cases hs : sym s k with
  | none => rw [(h k hk).1 hs] at hu; exact absurd hu (by simp)
  | some l =>
    obtain ⟨h1, h2⟩ := (h k hk).2 l hs
    rw [h2] at hu
    exact ⟨l, rfl, h1, (Option.some.inj hu).symm⟩

theorem agreeB_some {x y : ℕ} (h : agreeB (some x) (some y) = true) : x = y := by
  simpa [agreeB] using h

theorem fitsB_some {x l : ℕ} (h : fitsB (some x) l = true) : x = l := by
  simpa [fitsB] using h

/-- A word covered by two windows that agree wherever both have a letter. -/
theorem common_word (z0 : Fin a) (x y : ℤ)
    (hag : ∀ t < n, ∀ c c', u (x + t) = some c → u (y + t) = some c' → c = c') :
    ∃ w : ℕ → Fin a, CoversN u n x w ∧ CoversN u n y w := by
  refine ⟨fun t => match u (x + t) with
    | some c => c
    | none => (u (y + t)).getD z0, fun t ht => ?_, fun t ht => ?_⟩
  · cases hx : u (x + t) with
    | none => exact Or.inl rfl
    | some c => exact Or.inr (by simp [hx])
  · cases hy : u (y + t) with
    | none => exact Or.inl rfl
    | some c' =>
      right
      cases hx : u (x + t) with
      | none => simp [hx, hy]
      | some c => simp only [hx]; rw [hag t ht c c' hx hy]

theorem checkC_sound {i0 : ℤ} {F : List Bool} {cap : ℕ} (ctx : Ctx n a L u i0 F cap) (z0 : Fin a)
    {ρ : ℕ → Fin a} {K : ℕ} {lo : ℤ} {s : List Sym} (h : Real u i0 ρ K lo s)
    (hlen : s.length ≤ cap) {i j : ℕ} (hc : checkC n s i j = true) : False := by
  simp only [checkC, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨hij, hi⟩, hj⟩, hag⟩ := hc
  obtain ⟨w, hx, hy⟩ := common_word (n := n) (u := u) z0 (i0 + lo + i) (i0 + lo + j) (by
    intro t ht c c' h1 h2
    rw [show i0 + lo + (i : ℤ) + (t : ℤ) = i0 + lo + ((i + t : ℕ) : ℤ) by push_cast; ring] at h1
    rw [show i0 + lo + (j : ℤ) + (t : ℤ) = i0 + lo + ((j + t : ℕ) : ℤ) by push_cast; ring] at h2
    obtain ⟨l, hl, -, rfl⟩ := real_letter h (by omega) h1
    obtain ⟨l', hl', -, rfl⟩ := real_letter h (by omega) h2
    have := hag t ht
    rw [hl, hl'] at this
    rw [agreeB_some this])
  have hd := ctx.up.dvd_of_common hx hy
  have e : i0 + lo + (i : ℤ) - (i0 + lo + (j : ℤ)) = (i : ℤ) - j := by ring
  rw [e] at hd
  have hcap := ctx.hcap
  have hn := ctx.hn
  have : (i : ℤ) - j = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]; constructor <;> omega
  omega

theorem coversB_false {s : List Sym} {i : ℕ} {w : List ℕ} (h : coversB n s i w = false) :
    ∃ t < n, ∃ l, sym s (i + t) = some l ∧ l ≠ w.getD t 0 := by
  have h' : ¬ (coversB n s i w = true) := by simp [h]
  simp only [coversB, List.all_eq_true, List.mem_range, not_forall] at h'
  obtain ⟨t, ht, hf⟩ := h'
  refine ⟨t, ht, ?_⟩
  cases hs : sym s (i + t) with
  | none => rw [hs] at hf; simp [fitsB] at hf
  | some l =>
    rw [hs] at hf
    exact ⟨l, rfl, fun e => hf (by simp [fitsB, e])⟩

theorem checkW_sound {i0 : ℤ} {F : List Bool} {cap : ℕ} (ctx : Ctx n a L u i0 F cap) (z0 : Fin a)
    {ρ : ℕ → Fin a} {K : ℕ} {lo : ℤ} {s : List Sym} (h : Real u i0 ρ K lo s)
    (hinj : ∀ l < K, ∀ l' < K, ρ l = ρ l' → l = l')
    {w : List ℕ} {b : List ℕ} (hc : checkW n F K s w b = true) : False := by
  simp only [checkW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hwl, hwK⟩, hnc⟩, hcl⟩ := hc
  have hn := ctx.hn
  -- the word of letters and the window `q` that covers it
  obtain ⟨q, hq, -⟩ := ctx.up.cover (fun j : Fin n => ρ (w.getD j 0))
  have hq' : CoversN u n ((q : ℕ) : ℤ) (fun j => ρ (w.getD j 0)) := (coversN_iff _ _).mpr hq
  set r : ℕ := ((((q : ℕ) : ℤ) - i0) % n).toNat with hr
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hr0 := Int.emod_nonneg (((q : ℕ) : ℤ) - i0) hn'.ne'
  have hrn : r < n := by
    have := Int.emod_lt_of_pos (((q : ℕ) : ℤ) - i0) hn'; omega
  obtain ⟨hcomp, hfit⟩ := hcl r hrn
  set ib := b.getD r 0 with hib
  -- the window of class `r` and the window at `b r` cover a common word
  obtain ⟨z, hx, hy⟩ := common_word (n := n) (u := u) z0 ((q : ℕ) : ℤ) (i0 + lo + ib) (by
    intro t ht c c' h1 h2
    have hF : F.getD ((r + t) % n) false = false := by
      have h3 : u (i0 + (((q : ℕ) : ℤ) - i0 + t)) ≠ none := by
        rw [show i0 + (((q : ℕ) : ℤ) - i0 + t) = ((q : ℕ) : ℤ) + t by ring, h1]; simp
      rw [Ne, ctx.frame] at h3
      have e : ((((q : ℕ) : ℤ) - i0 + t) % n).toNat = (r + t) % n := by
        have e1 : (((r + t) % n : ℕ) : ℤ) = (((q : ℕ) : ℤ) - i0 + t) % n := by
          rw [Int.natCast_mod, Nat.cast_add, hr, Int.toNat_of_nonneg hr0, Int.emod_add_emod]
        omega
      rw [e] at h3
      simpa using h3
    have hf := hfit t ht
    rw [hF] at hf
    simp only [Bool.false_eq_true, false_or] at hf
    rw [show i0 + lo + (ib : ℤ) + (t : ℤ) = i0 + lo + ((ib + t : ℕ) : ℤ) by push_cast; ring] at h2
    obtain ⟨l, hl, -, rfl⟩ := real_letter h (by omega) h2
    rw [hl] at hf
    have h4 := hq' t ht
    rw [h1] at h4
    simp only [reduceCtorEq, Option.some.injEq, false_or] at h4
    rw [h4, fitsB_some hf])
  have hd := ctx.up.dvd_of_common hx hy
  -- hence the window at `b r` covers the word, but the checker saw that it does not
  obtain ⟨t, ht, l, hl, hne⟩ := coversB_false (hnc ib (by omega))
  have hk : ib + t < s.length := by omega
  obtain ⟨hlK, hu⟩ := (h (ib + t) hk).2 l hl
  have e : u (i0 + lo + ((ib + t : ℕ) : ℤ)) = u (((q : ℕ) : ℤ) + t) := by
    apply ctx.up.eq_of_dvd
    have : i0 + lo + ((ib + t : ℕ) : ℤ) - (((q : ℕ) : ℤ) + t)
        = -(((q : ℕ) : ℤ) - (i0 + lo + ib)) := by push_cast; ring
    rw [this]; exact hd.neg_right
  have h4 := hq' t ht
  rw [← e, hu] at h4
  simp only [reduceCtorEq, Option.some.injEq, false_or] at h4
  have hwt : w.getD t 0 < K := by
    have htl : t < w.length := by omega
    rw [List.getD_eq_getElem _ _ htl]
    exact hwK _ (List.getElem_mem htl)
  exact hne (hinj l hlK _ hwt h4)

theorem checkLeaf_sound {i0 : ℤ} {F : List Bool} {cap : ℕ} (ctx : Ctx n a L u i0 F cap)
    (z0 : Fin a) {ρ : ℕ → Fin a} {K : ℕ} {lo : ℤ} {s : List Sym} (h : Real u i0 ρ K lo s)
    (hinj : ∀ l < K, ∀ l' < K, ρ l = ρ l' → l = l') {wit : Wit}
    (hc : checkLeaf n F cap K lo s wit = true) : False := by
  cases wit with
  | C i j =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact checkC_sound ctx z0 h hc.1.1.1 hc.2
  | W w b =>
    simp only [checkLeaf, Bool.and_eq_true] at hc
    exact checkW_sound ctx z0 h hinj hc.2

theorem walk_sound {i0 : ℤ} {F : List Bool} {cap : ℕ} (ctx : Ctx n a L u i0 F cap) (z0 : Fin a)
    (look : List Bool → ℤ → List Sym → Option Wit) :
    ∀ (fuel : ℕ) (lo : ℤ) (s : List Sym) (K : ℕ) (right : Bool) (ρ : ℕ → Fin a),
      Real u i0 ρ K lo s → (∀ l < K, ∀ l' < K, ρ l = ρ l' → l = l') →
      walk n F look cap fuel lo s K right = true → False := by
  intro fuel
  induction fuel with
  | zero => intro lo s K right ρ _ _ hw; simp [walk] at hw
  | succ fuel ih =>
    intro lo s K right ρ hreal hinj hw
    simp only [walk, List.all_eq_true] at hw
    set p : ℤ := if right then lo + s.length else lo - 1 with hp
    -- one option `c`, with labels `K2`, `ρ2`, is the next state of `u`
    have key : ∃ (c : Sym) (ρ2 : ℕ → Fin a),
        c ∈ (if F.getD (p % n).toNat false then [none] else (List.range (K + 1)).map some) ∧
        Real u i0 ρ2 (if c = some K then K + 1 else K) (if right then lo else lo - 1)
          (if right then s ++ [c] else c :: s) ∧
        (∀ l < (if c = some K then K + 1 else K), ∀ l' < (if c = some K then K + 1 else K),
          ρ2 l = ρ2 l' → l = l') := by
      by_cases hF : F.getD (p % n).toNat false = true
      · have hu : u (i0 + p) = none := (ctx.frame p).mpr hF
        refine ⟨none, ρ, by simp only [hF, ↓reduceIte, List.mem_singleton], ?_, by simpa using hinj⟩
        simp only [reduceCtorEq, ite_false]
        exact hreal.extend right none ⟨fun _ => hu, by simp⟩
      · have hu : u (i0 + p) ≠ none := fun e => hF ((ctx.frame p).mp e)
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hu
        by_cases hex : ∃ l < K, ρ l = c
        · obtain ⟨l, hl, rfl⟩ := hex
          have hne : (some l : Sym) ≠ some K := by simp; omega
          refine ⟨some l, ρ, ?_, ?_, ?_⟩
          · simp only [hF, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨l, by omega, rfl⟩
          · simp only [hne, ↓reduceIte]
            exact hreal.extend right (some l)
              ⟨by simp, fun l' e => by cases e; exact ⟨hl, hc⟩⟩
          · simp only [hne, ↓reduceIte]; exact hinj
        · have hρ : ∀ l < K, Function.update ρ K c l = ρ l := fun l hl =>
            Function.update_of_ne (by omega) _ _
          refine ⟨some K, Function.update ρ K c, ?_, ?_, ?_⟩
          · simp only [hF, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨K, by omega, rfl⟩
          · simp only [↓reduceIte]
            exact (hreal.mono (Nat.le_succ K) hρ).extend right (some K)
              ⟨by simp, fun l' e => by
                cases e; exact ⟨Nat.lt_succ_self _, by rw [Function.update_self]; exact hc⟩⟩
          · simp only [↓reduceIte]
            intro l hl l' hl' e
            by_cases h1 : l = K <;> by_cases h2 : l' = K
            · omega
            · subst h1
              rw [Function.update_self, hρ l' (by omega)] at e
              exact absurd ⟨l', by omega, e.symm⟩ hex
            · subst h2
              rw [Function.update_self, hρ l (by omega)] at e
              exact absurd ⟨l, by omega, e⟩ hex
            · rw [hρ l (by omega), hρ l' (by omega)] at e
              exact hinj l (by omega) l' (by omega) e
    obtain ⟨c, ρ2, hmem, hreal2, hinj2⟩ := key
    have hstep := hw c hmem
    cases hlook : look F (if right then lo else lo - 1) (if right then s ++ [c] else c :: s) with
    | some wit =>
      rw [hlook] at hstep
      exact checkLeaf_sound ctx z0 hreal2 hinj2 hstep
    | none =>
      rw [hlook] at hstep
      exact ih _ _ _ _ ρ2 hreal2 hinj2 hstep

theorem mem_allFrames : ∀ (k : ℕ) (l : List Bool), l.length = k → l ∈ allFrames k := by
  intro k
  induction k with
  | zero => intro l hl; simp [allFrames, List.length_eq_zero_iff.mp hl]
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons b t =>
      simp only [allFrames, List.mem_flatMap]
      refine ⟨t, ih t (by simpa using hl), ?_⟩
      cases b <;> simp

/-- **Soundness of the certificate check** (Lemma 26 and Proposition 28 of the paper). -/
theorem tree_sound {n d cap : ℕ} {look : List Bool → ℤ → List Sym → Option Wit}
    (hcheck : checkAll n d look cap = true) (hn : 0 < n) (hdn : d ≤ n) (hcap : cap ≤ 2 ^ (n - d))
    {a L : ℕ} {u : ℤ → Option (Fin a)} (ha : 2 ≤ a) (h : IsUpcycle n a L u)
    (hd : ∀ i : ℤ, wildcards u n i = d) : False := by
  have hLen := h.length_mul hd
  have hL : cap ≤ L := by
    have e : a ^ n = a ^ (n - d) * a ^ d := by rw [← pow_add]; congr 1; omega
    rw [e] at hLen
    have : L = a ^ (n - d) := Nat.eq_of_mul_eq_mul_right (by positivity) hLen
    rw [this]
    exact hcap.trans (Nat.pow_le_pow_left ha _)
  let z0 : Fin a := ⟨0, by omega⟩
  obtain ⟨q, hq, -⟩ := h.cover (fun _ => z0)
  set i0 : ℤ := ((q : ℕ) : ℤ) with hi0
  let F : List Bool := List.ofFn (fun j : Fin n => decide (u (i0 + (j : ℕ)) = none))
  have hFlen : F.length = n := by simp [F]
  have hFget : ∀ k (hk : k < n), F.getD k false = decide (u (i0 + k) = none) := by
    intro k hk
    simp [F, List.getD_eq_getElem?_getD, hk]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ctx : Ctx n a L u i0 F cap := by
    refine ⟨h, hn, hL, fun x => ?_⟩
    have h0 := Int.emod_nonneg x hn'.ne'
    have h1 := Int.emod_lt_of_pos x hn'
    rw [h.none_iff_emod ha hn i0 x, hFget _ (by omega), decide_eq_true_iff,
      Int.toNat_of_nonneg h0]
  simp only [checkAll, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcheck
  have hcount : F.count true = d := by
    rw [← hd i0]
    simp only [F, wildcards, List.count_ofFn]
    congr 1
  rcases hcheck F (mem_allFrames n F hFlen) with hne | hw
  · exact hne hcount
  · refine walk_sound ctx z0 look _ _ _ _ _ (fun _ => z0) ?_ ?_ hw
    · intro k hk
      have hk' : k < n := by simpa [rootState, hFlen] using hk
      have hs : sym (rootState F) k = if F.getD k false then none else some 0 := by
        simp [sym, rootState, List.getD_eq_getElem?_getD]
        have : k < F.length := by omega
        simp [List.getElem?_eq_getElem this]
      rw [hs, hFget k hk']
      have hcov := hq ⟨k, hk'⟩
      by_cases hu : u (i0 + k) = none
      · simp [hu]
      · simp only [hu, decide_false, Bool.false_eq_true, ite_false, reduceCtorEq, false_imp_iff,
          Option.some.injEq, true_and]
        intro l hl; subst hl
        exact ⟨Nat.one_pos, by simpa [hu] using hcov⟩
    · intro l hl l' hl' _; omega

end Tree
end HP17
