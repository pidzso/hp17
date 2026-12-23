import HP17.Upcycle
import HP17.Register
import HP17.Euler

/-!
# The lift criterion (Theorem 15): an admissible function gives an upcycle

The overlap graph of Section 3 is written in track coordinates.  A window of a cyclic word with
wildcards at the positions `0 mod 4` is determined by its phase `c` (the place of its wildcard
column) and by the three letter columns; reading the letters of the residue classes `1, 2, 3`
modulo 4 as three tracks, the columns are the current windows `X₁, X₂, X₃` of length `d` of the
tracks.  A shift by one position lowers the phase by one and advances one track by one letter:
track 1 at phase 3, track 2 at phase 2, track 3 at phase 1, none at phase 0.  `Good` says that
the image of the window is a window of `◇100◇011`.
-/

namespace HP17

variable {d : ℕ}

/-- A window in track coordinates: phase and the three columns. -/
abbrev Raw (d : ℕ) := Fin 4 × (Fin d → Bool) × (Fin d → Bool) × (Fin d → Bool)

/-- The image `(b₁, b₂, b₃)` of the columns is a window of `◇100◇011` of phase `c`:
`100, 011` at phases 0 and 3, `000, 111` at phase 2, `010, 101` at phase 1. -/
def goodB (c : Fin 4) (b1 b2 b3 : Bool) : Bool :=
  if c.val = 2 then (b1 == b2) && (b2 == b3)
  else if c.val = 1 then (b1 != b2) && (b3 == b1)
  else (b1 != b2) && (b2 == b3)

def Good (φ : (Fin d → Bool) → Bool) (e : Raw d) : Prop :=
  goodB e.1 (φ e.2.1) (φ e.2.2.1) (φ e.2.2.2) = true

instance (φ : (Fin d → Bool) → Bool) : DecidablePred (Good φ) := fun _ => by
  unfold Good; infer_instance

/-- The patterns of the lift `𝒲(φ)`: the edges of the overlap graph. -/
abbrev LE (φ : (Fin d → Bool) → Bool) := {e : Raw d // Good φ e}

/-- `y` moved one place to the right, with first letter `0`. -/
def ush (y : Fin d → Bool) : Fin d → Bool :=
  fun i => if h : i.val = 0 then false else y ⟨i.val - 1, by have := i.2; omega⟩

/-- Tail vertex of a window (its first `4d - 1` symbols). -/
def tl (e : Raw d) : Raw d :=
  if e.1.val = 3 then (0, e.2.1, e.2.2.1, e.2.2.2)
  else if e.1.val = 2 then (3, ush e.2.1, e.2.2.1, e.2.2.2)
  else if e.1.val = 1 then (2, e.2.1, ush e.2.2.1, e.2.2.2)
  else (1, e.2.1, e.2.2.1, ush e.2.2.2)

/-- Head vertex of a window (its last `4d - 1` symbols). -/
def hdv (e : Raw d) : Raw d :=
  if e.1.val = 0 then (0, e.2.1, e.2.2.1, e.2.2.2)
  else if e.1.val = 3 then (3, pre e.2.1 false, e.2.2.1, e.2.2.2)
  else if e.1.val = 2 then (2, e.2.1, pre e.2.2.1 false, e.2.2.2)
  else (1, e.2.1, e.2.2.1, pre e.2.2.2 false)

theorem ush_sh (x : Fin d → Bool) (s : Bool) : ush (sh x s) = pre x false := by
  funext i
  simp only [ush, sh, pre]
  by_cases h : i.val = 0
  · simp [h]
  · have h1 : i.val - 1 + 1 < d := by have := i.2; omega
    simp only [h, h1, ↓reduceDIte, ↓reduceIte]
    congr 1; apply Fin.ext; simp; omega

theorem ush_eq_pre {x y : Fin d → Bool} (h : ush y = pre x false) (i : ℕ) (hi : i + 1 < d) :
    y ⟨i, by omega⟩ = x ⟨i + 1, hi⟩ := by
  have := congrFun h ⟨i + 1, hi⟩
  simpa [ush, pre] using this

theorem sh_inj {x x' : Fin d → Bool} {s s' : Bool} (hd : 0 < d) (h : sh x s = sh x' s') :
    s = s' ∧ ∀ i (hi : i + 1 < d), x ⟨i + 1, hi⟩ = x' ⟨i + 1, hi⟩ := by
  constructor
  · have := congrFun h ⟨d - 1, by omega⟩
    have h1 : ¬ (d - 1 + 1 < d) := by omega
    simpa [sh, h1] using this
  · intro i hi
    have := congrFun h ⟨i, by omega⟩
    simpa [sh, hi] using this

section sigma

variable [NeZero d] (φ : (Fin d → Bool) → Bool)

/-- The letter appended to `X` so that the new column has value `β`. -/
def sstar (X : Fin d → Bool) (β : Bool) : Bool :=
  if φ (sh X (X 0)) = β then X 0 else !(X 0)

theorem bool_L1 : ∀ A A' B B' β : Bool, A.toNat + A'.toNat + B.toNat + B'.toNat = 2 →
    (A ≠ β ∨ A' ≠ β) → (B = β ∨ B' = β) := by decide

theorem bool_L2 : ∀ A A' B B' β : Bool, A.toNat + A'.toNat + B.toNat + B'.toNat = 2 →
    A ≠ β → A' ≠ β → (B = β ∧ B' = β) := by decide

variable {φ}

theorem adv_good (hS : StarCond φ) {X : Fin d → Bool} {β : Bool} (h : φ X ≠ β) :
    φ (sh X (sstar φ X β)) = β := by
  have h1 := bool_L1 _ _ _ _ β (hS X) (by
    have := pre_self X
    cases hx : X 0 <;> rw [hx] at this <;> rw [this]
    · exact Or.inl h
    · exact Or.inr h)
  unfold sstar
  by_cases hc : φ (sh X (X 0)) = β
  · rw [if_pos hc]; exact hc
  · rw [if_neg hc]
    cases hx : X 0 <;> rw [hx] at hc <;> simp only [Bool.not_false, Bool.not_true]
    · exact h1.resolve_left hc
    · exact h1.resolve_right hc

theorem adv_inj (hS : StarCond φ) {X X' : Fin d → Bool} {β : Bool} (h : φ X ≠ β)
    (h' : φ X' ≠ β) (he : sh X (sstar φ X β) = sh X' (sstar φ X' β)) : X = X' := by
  obtain ⟨hs, htl⟩ := sh_inj (dpos (d := d)) he
  by_cases h0 : X 0 = X' 0
  · funext i
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext (by simpa using hi)
      rw [this]; exact h0
    · have := htl (i.val - 1) (by have := i.2; omega)
      have e : (⟨i.val - 1 + 1, by have := i.2; omega⟩ : Fin d) = i := Fin.ext (by simp; omega)
      rwa [e] at this
  · exfalso
    have hX' : X' = pre X (!(X 0)) := by
      funext i
      simp only [pre]
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext (by simpa using hi)
        simp only [hi, ↓reduceIte]; rw [this]
        cases a : X 0 <;> cases b : X' 0 <;> simp_all
      · have := htl (i.val - 1) (by have := i.2; omega)
        have e : (⟨i.val - 1 + 1, by have := i.2; omega⟩ : Fin d) = i := Fin.ext (by simp; omega)
        rw [e] at this
        simp only [hi, ↓reduceIte]; exact this.symm
    have hsh : sh X' = sh X := by funext s; rw [hX', sh_pre]
    have hboth := bool_L2 _ _ _ _ β (hS X)
      (by have := pre_self X
          cases hx : X 0 <;> rw [hx] at this hX'
          · rw [this]; exact h
          · simp only [Bool.not_true] at hX'; rw [← hX']; exact h')
      (by have := pre_self X
          cases hx : X 0 <;> rw [hx] at this hX'
          · simp only [Bool.not_false] at hX'; rw [← hX']; exact h'
          · rw [this]; exact h)
    have e1 : sstar φ X β = X 0 := by
      unfold sstar
      have : φ (sh X (X 0)) = β := by cases X 0 <;> [exact hboth.1; exact hboth.2]
      rw [if_pos this]
    have e2 : sstar φ X' β = X' 0 := by
      unfold sstar
      have : φ (sh X' (X' 0)) = β := by rw [hsh]; cases X' 0 <;> [exact hboth.1; exact hboth.2]
      rw [if_pos this]
    rw [e1, e2] at hs
    exact h0 hs

variable (φ)

/-- The successor map: a pairing of in-edges with out-edges at every vertex. -/
def σraw (e : Raw d) : Raw d :=
  if e.1.val = 0 then (3, e.2.1, e.2.2.1, e.2.2.2)
  else if e.1.val = 3 then (2, sh e.2.1 (sstar φ e.2.1 (φ e.2.2.1)), e.2.2.1, e.2.2.2)
  else if e.1.val = 2 then (1, e.2.1, sh e.2.2.1 (sstar φ e.2.2.1 (!φ e.2.2.1)), e.2.2.2)
  else (0, e.2.1, e.2.2.1, sh e.2.2.2 (sstar φ e.2.2.2 (φ e.2.2.1)))

variable {φ}

theorem bnot_ne (b : Bool) : b ≠ !b := by cases b <;> simp

theorem σraw_good (hS : StarCond φ) {e : Raw d} (he : Good φ e) : Good φ (σraw φ e) := by
  obtain ⟨c, X1, X2, X3⟩ := e
  unfold Good at he ⊢
  fin_cases c <;> simp only [σraw, goodB] at he ⊢ <;> simp at he ⊢
  · exact he
  · obtain ⟨h1, h2⟩ := he
    have := adv_good hS (X := X3) (β := φ X2) (by rw [h2]; exact h1)
    exact ⟨h1, this.symm⟩
  · obtain ⟨h1, h2⟩ := he
    have := adv_good hS (X := X2) (β := !φ X2) (bnot_ne _)
    rw [this]
    refine ⟨?_, by rw [← h2, h1]⟩
    rw [h1]; cases φ X2 <;> simp
  · obtain ⟨h1, h2⟩ := he
    have := adv_good hS (X := X1) (β := φ X2) h1
    exact ⟨this, h2⟩

theorem σraw_follow (e : Raw d) : hdv e = tl (σraw φ e) := by
  obtain ⟨c, X1, X2, X3⟩ := e
  fin_cases c <;> simp [σraw, hdv, tl, ush_sh]

theorem σraw_inj (hS : StarCond φ) {e e' : Raw d} (he : Good φ e) (he' : Good φ e')
    (h : σraw φ e = σraw φ e') : e = e' := by
  obtain ⟨c, X1, X2, X3⟩ := e
  obtain ⟨c', Y1, Y2, Y3⟩ := e'
  unfold Good at he he'
  fin_cases c <;> fin_cases c' <;> simp only [σraw, goodB] at he he' h <;> simp at he he' h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, h3⟩ := h
    have := adv_inj hS (β := φ X2) (by rw [he.2]; exact he.1) (by rw [he'.2]; exact he'.1) h3
    rw [this]
  · obtain ⟨rfl, h2, rfl⟩ := h
    by_cases hφ : φ X2 = φ Y2
    · rw [← hφ] at h2
      have := adv_inj hS (β := !φ X2) (bnot_ne _) (by rw [← hφ]; exact bnot_ne _) h2
      rw [this]
    · exfalso
      have a1 := adv_good hS (X := X2) (β := !φ X2) (bnot_ne _)
      have a2 := adv_good hS (X := Y2) (β := !φ Y2) (bnot_ne _)
      rw [h2, a2] at a1
      cases hx : φ X2 <;> cases hy : φ Y2 <;> simp_all
  · obtain ⟨h1, rfl, rfl⟩ := h
    have := adv_inj hS (β := φ X2) he.1 he'.1 h1
    rw [this]

/-- The successor map on the patterns of the lift. -/
def σE (hS : StarCond φ) (e : LE φ) : LE φ := ⟨σraw φ e.1, σraw_good hS e.2⟩

theorem σE_inj (hS : StarCond φ) : Function.Injective (σE hS) := by
  intro e e' h
  exact Subtype.ext (σraw_inj hS e.2 e'.2 (congrArg Subtype.val h))

end sigma

section conn

variable [NeZero d] {φ : (Fin d → Bool) → Bool}

/-- Consecutive windows: the head of `e` is the tail of `f`. -/
abbrev Fol (φ : (Fin d → Bool) → Bool) (e f : LE φ) : Prop := hdv e.1 = tl f.1

abbrev ReachE (φ : (Fin d → Bool) → Bool) := Relation.ReflTransGen (Fol φ)

omit [NeZero d] in
theorem gedge_flip {x y : Fin d → Bool} (h : GEdge φ x y) : φ y = !φ x := by
  obtain ⟨s, -, hne⟩ := h
  cases a : φ y <;> cases b : φ x <;> simp_all

omit [NeZero d] in
/-- Lemma 13, the direction used: three simultaneous edges of `G_φ` give four shifts. -/
theorem four_step {X1 X2 X3 Y1 Y2 Y3 : Fin d → Bool} (hg : Good φ (0, X1, X2, X3))
    (h1 : GEdge φ X1 Y1) (h2 : GEdge φ X2 Y2) (h3 : GEdge φ X3 Y3) :
    ∃ hg' : Good φ (0, Y1, Y2, Y3), ReachE φ ⟨_, hg⟩ ⟨_, hg'⟩ := by
  have f1 := gedge_flip h1
  have f2 := gedge_flip h2
  have f3 := gedge_flip h3
  obtain ⟨s1, rfl, -⟩ := h1
  obtain ⟨s2, rfl, -⟩ := h2
  obtain ⟨s3, rfl, -⟩ := h3
  have hg0 := hg
  unfold Good at hg0
  simp [goodB] at hg0
  obtain ⟨hne, heq⟩ := hg0
  have g3 : Good φ (3, X1, X2, X3) := by unfold Good; simp [goodB]; exact ⟨hne, heq⟩
  have g2 : Good φ (2, sh X1 s1, X2, X3) := by
    unfold Good; simp [goodB]; rw [f1]
    refine ⟨?_, heq⟩
    cases a : φ X1 <;> cases b : φ X2 <;> simp_all
  have g1 : Good φ (1, sh X1 s1, sh X2 s2, X3) := by
    unfold Good; simp [goodB]; rw [f1, f2]
    cases a : φ X1 <;> cases b : φ X2 <;> cases c : φ X3 <;> simp_all
  have g0 : Good φ (0, sh X1 s1, sh X2 s2, sh X3 s3) := by
    unfold Good; simp [goodB]; rw [f1, f2, f3]
    cases a : φ X1 <;> cases b : φ X2 <;> cases c : φ X3 <;> simp_all
  refine ⟨g0, ?_⟩
  have e1 : Fol φ ⟨_, hg⟩ ⟨_, g3⟩ := by simp [Fol, hdv, tl]
  have e2 : Fol φ ⟨_, g3⟩ ⟨_, g2⟩ := by simp [Fol, hdv, tl, ush_sh]
  have e3 : Fol φ ⟨_, g2⟩ ⟨_, g1⟩ := by simp [Fol, hdv, tl, ush_sh]
  have e4 : Fol φ ⟨_, g1⟩ ⟨_, g0⟩ := by simp [Fol, hdv, tl, ush_sh]
  exact (((Relation.ReflTransGen.single e1).tail e2).tail e3).tail e4

omit [NeZero d] in
theorem walks_reach : ∀ (N : ℕ) {X1 X2 X3 Y1 Y2 Y3 : Fin d → Bool}
    (hg : Good φ (0, X1, X2, X3)), WalkN (GEdge φ) N X1 Y1 → WalkN (GEdge φ) N X2 Y2 →
    WalkN (GEdge φ) N X3 Y3 → ∃ hg' : Good φ (0, Y1, Y2, Y3), ReachE φ ⟨_, hg⟩ ⟨_, hg'⟩ := by
  intro N
  induction N with
  | zero =>
    intro X1 X2 X3 Y1 Y2 Y3 hg w1 w2 w3
    cases w1; cases w2; cases w3
    exact ⟨hg, Relation.ReflTransGen.refl⟩
  | succ N ih =>
    intro X1 X2 X3 Y1 Y2 Y3 hg w1 w2 w3
    cases w1 with
    | succ e1 r1 =>
      cases w2 with
      | succ e2 r2 =>
        cases w3 with
        | succ e3 r3 =>
          obtain ⟨hg', hr⟩ := four_step hg e1 e2 e3
          obtain ⟨hg'', hr'⟩ := ih hg' r1 r2 r3
          exact ⟨hg'', hr.trans hr'⟩

/-- Lemma 7 (ii) for period 2: walks of every large length of the right parity. -/
theorem exists_walks (h : Admissible φ) : ∃ N0 : ℕ, ∀ (x y : Fin d → Bool) (N : ℕ), N0 ≤ N →
    φ y = xor (φ x) (decide (N % 2 = 1)) → WalkN (GEdge φ) N x y := by
  obtain ⟨-, hsc, -, hq⟩ := h
  let z : Fin d → Bool := fun _ => false
  let S : Set ℕ := {l | WalkN (GEdge φ) l z z}
  have hcl : ∀ m, m ∈ AddSubmonoid.closure S → m ∈ S := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact hx
    | zero => exact WalkN.zero z
    | add x y _ _ hx hy => exact WalkN.trans hx hy
  have hg : Nat.setGcd S ∣ 2 := by
    apply hq
    intro x l hw
    obtain ⟨a, ha⟩ := hsc z x
    obtain ⟨b, hb⟩ := hsc x z
    have h1 : Nat.setGcd S ∣ a + b := Nat.setGcd_dvd_of_mem (s := S) (ha.trans hb)
    have h2 : Nat.setGcd S ∣ a + l + b := Nat.setGcd_dvd_of_mem (s := S) ((ha.trans hw).trans hb)
    have e : a + l + b = (a + b) + l := by ring
    rw [e] at h2
    exact (Nat.dvd_add_right h1).mp h2
  obtain ⟨n0, hn0⟩ := Nat.exists_mem_closure_of_ge S
  choose a ha using fun x => hsc x z
  choose b hb using fun y => hsc z y
  refine ⟨n0 + ∑ x, a x + ∑ y, b y, fun x y N hN hpar => ?_⟩
  have hax : a x ≤ ∑ x, a x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have hby : b y ≤ ∑ y, b y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
  have p1 := walk_parity (ha x)
  have p2 := walk_parity (hb y)
  have heven : 2 ∣ N - a x - b y := by
    rw [p2, p1] at hpar
    by_cases c1 : a x % 2 = 1 <;> by_cases c2 : b y % 2 = 1 <;> by_cases c3 : N % 2 = 1 <;>
      simp [c1, c2, c3] at hpar <;> omega
  have hm : WalkN (GEdge φ) (N - a x - b y) z z :=
    hcl _ (hn0 _ (by omega) (hg.trans heven))
  have := ((ha x).trans hm).trans (hb y)
  have e : a x + (N - a x - b y) + b y = N := by omega
  rwa [e] at this

theorem σraw_phase (e : Raw d) : (σraw φ e).1.val = (e.1.val + 3) % 4 := by
  obtain ⟨c, X1, X2, X3⟩ := e
  fin_cases c <;> simp [σraw]

theorem to_zero (hS : StarCond φ) : ∀ (k : ℕ) (e : LE φ), e.1.1.val = k →
    ∃ e0 : LE φ, e0.1.1.val = 0 ∧ ReachE φ e e0 := by
  intro k
  induction k with
  | zero => intro e he; exact ⟨e, he, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro e he
    have hp : (σE hS e).1.1.val = k := by
      show (σraw φ e.1).1.val = k
      rw [σraw_phase, he]; have := e.1.1.2; omega
    obtain ⟨e0, h0, hr⟩ := ih (σE hS e) hp
    exact ⟨e0, h0, Relation.ReflTransGen.head (σraw_follow e.1) hr⟩

theorem from_zero (hS : StarCond φ) : ∀ (k : ℕ) (f : LE φ), (f.1.1.val + k) % 4 = 0 →
    ∃ e0 : LE φ, e0.1.1.val = 0 ∧ ReachE φ e0 f := by
  have hsur : Function.Surjective (σE hS) := Finite.injective_iff_surjective.mp (σE_inj hS)
  intro k
  induction k with
  | zero =>
    intro f hf
    exact ⟨f, by have := f.1.1.2; omega, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro f hf
    obtain ⟨g, rfl⟩ := hsur f
    have hp : (σE hS g).1.1.val = (g.1.1.val + 3) % 4 := σraw_phase g.1
    obtain ⟨e0, h0, hr⟩ := ih g (by have := g.1.1.2; omega)
    exact ⟨e0, h0, hr.tail (σraw_follow g.1)⟩

/-- Lemma 14, the direction used: the overlap graph of an admissible function is strongly
connected. -/
theorem lift_connected (h : Admissible φ) (e f : LE φ) : ReachE φ e f := by
  have hS := h.1
  obtain ⟨e0, he0, hr1⟩ := to_zero hS _ e rfl
  obtain ⟨f0, hf0, hr2⟩ := from_zero hS ((4 - f.1.1.val) % 4) f (by have := f.1.1.2; omega)
  obtain ⟨N0, hN0⟩ := exists_walks h
  obtain ⟨⟨c, X1, X2, X3⟩, hgX⟩ := e0
  obtain ⟨⟨c', Y1, Y2, Y3⟩, hgY⟩ := f0
  have hc : c = 0 := Fin.ext he0
  have hc' : c' = 0 := Fin.ext hf0
  subst hc; subst hc'
  have hX := hgX
  have hY := hgY
  unfold Good at hX hY
  simp [goodB] at hX hY
  let N := if φ Y1 = φ X1 then 2 * N0 else 2 * N0 + 1
  have hN : N0 ≤ N := by simp only [N]; split <;> omega
  have hpar : ∀ {x y : Fin d → Bool}, (φ y = φ x ↔ φ Y1 = φ X1) →
      φ y = xor (φ x) (decide (N % 2 = 1)) := by
    intro x y hxy
    by_cases hc : φ Y1 = φ X1
    · have : ¬ (N % 2 = 1) := by simp only [N, hc, ↓reduceIte]; omega
      simp [this, hxy.mpr hc]
    · have : N % 2 = 1 := by simp only [N, hc, ↓reduceIte]; omega
      have hne : φ y ≠ φ x := fun e => hc (hxy.mp e)
      simp only [this, decide_true, Bool.xor_true]
      cases a : φ y <;> cases b : φ x <;> simp_all
  have w1 := hN0 X1 Y1 N hN (hpar Iff.rfl)
  have w2 := hN0 X2 Y2 N hN (hpar (by
    cases a : φ X1 <;> cases b : φ X2 <;> cases a' : φ Y1 <;> cases b' : φ Y2 <;> simp_all))
  have w3 := hN0 X3 Y3 N hN (hpar (by
    cases a : φ X1 <;> cases b : φ X2 <;> cases c : φ X3 <;> cases a' : φ Y1 <;>
      cases b' : φ Y2 <;> cases c' : φ Y3 <;> simp_all))
  obtain ⟨hg', hr⟩ := walks_reach N hgX w1 w2 w3
  exact (hr1.trans hr).trans hr2

omit [NeZero d] in
theorem lift_nonempty (h : Admissible φ) : Nonempty (LE φ) := by
  obtain ⟨-, -, -, hq⟩ := h
  have : ∃ (x : Fin d → Bool) (l : ℕ), WalkN (GEdge φ) l x x ∧ l ≠ 0 := by
    by_contra hno
    push_neg at hno
    have := hq 0 (fun x l hw => by rw [hno x l hw])
    omega
  obtain ⟨x, l, hw, hl⟩ := this
  cases hw with
  | zero => exact absurd rfl hl
  | @succ k _ y _ he _ =>
    have f := gedge_flip he
    refine ⟨⟨(0, y, x, x), ?_⟩⟩
    unfold Good; simp [goodB, f]

/-- The Euler circuit of the overlap graph, as a periodic enumeration of the lift. -/
theorem lift_cycle (h : Admissible φ) :
    ∃ (M : ℕ) (P : ℕ → LE φ), 0 < M ∧ (∀ i, P (i + M) = P i) ∧
      (∀ i, hdv (P i).1 = tl (P (i + 1)).1) ∧
      (∀ e, ∃ i < M, P i = e) ∧ (∀ i < M, ∀ j < M, P i = P j → i = j) := by
  haveI := lift_nonempty h
  classical
  exact euler_cycle (fun e : LE φ => tl e.1) (fun e : LE φ => hdv e.1) (σE h.1) (σE_inj h.1)
    (fun e => σraw_follow e.1) (lift_connected h)

end conn

end HP17
