import Mathlib

/-!
# Euler circuits of finite balanced digraphs

Edges `E`, vertices `V`, tail `s` and head `t`.  Balance is given by an injective map `σ` with
`t e = s (σ e)` (a pairing of the in-edges and out-edges at every vertex), connectivity by edge
walks.  `euler_cycle` produces a cyclic enumeration of all edges in which consecutive edges are
consecutive in the digraph.
-/

namespace HP17

section euler

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (s t : E → V)

theorem chain_count (v : V) : ∀ (l : List E) (hl : l ≠ []),
    l.IsChain (fun e f => t e = s f) →
    l.countP (fun e => decide (t e = v)) + (if s (l.head hl) = v then 1 else 0)
      = l.countP (fun e => decide (s e = v)) + (if t (l.getLast hl) = v then 1 else 0)
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by
    by_cases h1 : t a = v <;> by_cases h2 : s a = v <;> simp [List.countP_cons, h1, h2]
  | a :: b :: l, _, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_count v (b :: l) (by simp) hc.2
    have hab := hc.1
    by_cases h1 : s b = v <;> by_cases h2 : s a = v <;> by_cases h3 : t b = v <;>
      simp [List.countP_cons, hab, h1, h2, h3] at ih ⊢ <;> omega

theorem exists_exit {R : E → E → Prop} {S : E → Prop} {a b : E}
    (h : Relation.ReflTransGen R a b) (ha : S a) (hb : ¬ S b) : ∃ e f, S e ∧ ¬ S f ∧ R e f := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hSb : S b
    · exact ⟨b, c, hSb, hb, hbc⟩
    · exact ih hSb

/-- A closed trail through all edges, as a list. -/
theorem euler_list [Nonempty E] (σ : E → E) (hσ : Function.Injective σ)
    (hf : ∀ e, t e = s (σ e))
    (hconn : ∀ e f, Relation.ReflTransGen (fun e f => t e = s f) e f) :
    ∃ l : List E, l ≠ [] ∧ l.Nodup ∧ (∀ e, e ∈ l) ∧ l.IsChain (fun e f => t e = s f) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, t x = s y := by
  classical
  let R : E → E → Prop := fun e f => t e = s f
  let Q : ℕ → Prop := fun k => ∃ l : List E, l.Nodup ∧ l.IsChain R ∧ l.length = k
  have hcard : 1 ≤ Fintype.card E := Fintype.card_pos
  have hQ1 : Q 1 := ⟨[Classical.arbitrary E], by simp, by simp, rfl⟩
  have hmaxle : ∀ l : List E, l.Nodup → l.IsChain R → l.length ≤ Nat.findGreatest Q (Fintype.card E) :=
    fun l hn hc => Nat.le_findGreatest hn.length_le_card ⟨l, hn, hc, rfl⟩
  obtain ⟨l, hnd, hch, hlen⟩ : Q (Nat.findGreatest Q (Fintype.card E)) :=
    Nat.findGreatest_spec hcard hQ1
  have hpos : 1 ≤ l.length := by rw [hlen]; exact Nat.le_findGreatest hcard hQ1
  have hl : l ≠ [] := by intro h; rw [h] at hpos; simp at hpos
  -- the trail is closed
  have hclosed : t (l.getLast hl) = s (l.head hl) := by
    by_contra hc
    have hcount := chain_count s t (t (l.getLast hl)) l hl hch
    rw [if_neg (fun h => hc h.symm), if_pos rfl] at hcount
    obtain ⟨e, he, hte, hnot⟩ : ∃ e ∈ l, t e = t (l.getLast hl) ∧ σ e ∉ l := by
      by_contra hno
      push_neg at hno
      have hsub : (l.filter (fun e => decide (t e = t (l.getLast hl)))).map σ ⊆
          l.filter (fun e => decide (s e = t (l.getLast hl))) := by
        intro g hg
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
        simp only [List.mem_filter, decide_eq_true_eq] at he ⊢
        exact ⟨hno e he.1 he.2, by rw [← hf, he.2]⟩
      have hnd' : ((l.filter (fun e => decide (t e = t (l.getLast hl)))).map σ).Nodup :=
        (hnd.filter _).map hσ
      have := (List.subperm_of_subset hnd' hsub).length_le
      rw [List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at this
      omega
    have h1 : (l ++ [σ e]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      rintro rfl; rw [hb] at ha; exact hnot ha
    have h2 : (l ++ [σ e]).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch, by simp, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hl] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy
      show t (l.getLast hl) = s (σ e)
      rw [← hf, hte]
    have := hmaxle _ h1 h2
    rw [List.length_append, List.length_singleton, hlen] at this
    omega
  -- it uses every edge
  have hall : ∀ e, e ∈ l := by
    by_contra hno
    push_neg at hno
    obtain ⟨g, hg⟩ := hno
    obtain ⟨e, f, he, hfn, hef⟩ :=
      exists_exit (S := fun x => x ∈ l) (hconn (l.head hl) g) (List.head_mem hl) hg
    obtain ⟨A, B, rfl⟩ := List.append_of_mem he
    have hch' : ((A ++ [e]) ++ B).IsChain R := by simpa using hch
    rw [List.isChain_append] at hch'
    obtain ⟨hAe, hB, -⟩ := hch'
    have hperm : (B ++ ((A ++ [e]) ++ [f])).Perm (f :: (A ++ e :: B)) := by
      have h1 : (B ++ (A ++ [e])).Perm (A ++ e :: B) := by
        have := List.perm_append_comm (l₁ := B) (l₂ := A ++ [e])
        simpa using this
      have h2 : (B ++ ((A ++ [e]) ++ [f])).Perm (f :: (B ++ (A ++ [e]))) := by
        rw [← List.append_assoc]
        exact List.perm_append_singleton _ _
      exact h2.trans (h1.cons f)
    have h1 : (B ++ ((A ++ [e]) ++ [f])).Nodup := by
      rw [hperm.nodup_iff, List.nodup_cons]
      exact ⟨hfn, hnd⟩
    have h2 : (B ++ ((A ++ [e]) ++ [f])).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hB, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hAe, by simp, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
          Option.some.injEq, List.head?_cons] at hx hy
        subst hx; subst hy; exact hef
      · intro x hx y hy
        have hx' : (A ++ e :: B).getLast hl = x := by
          have : (A ++ e :: B).getLast? = some x := by
            simp only [Option.mem_def] at hx
            simp [List.getLast?_append, List.getLast?_cons, hx]
          rw [List.getLast?_eq_some_getLast hl] at this
          exact Option.some.inj this
        have hy' : (A ++ e :: B).head hl = y := by
          have : (A ++ e :: B).head? = some y := by
            simp only [Option.mem_def] at hy
            cases A with
            | nil => simpa using hy
            | cons a A => simpa using hy
          rw [List.head?_eq_some_head hl] at this
          exact Option.some.inj this
        show t x = s y
        rw [← hx', ← hy']; exact hclosed
    have := hmaxle _ h1 h2
    rw [hperm.length_eq, List.length_cons, hlen] at this
    omega
  refine ⟨l, hl, hnd, hall, hch, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hl] at hx
  rw [List.head?_eq_some_head hl] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx; subst hy; exact hclosed

/-- **Euler circuit**, as a periodic enumeration `P` of the edges. -/
theorem euler_cycle [Nonempty E] (σ : E → E) (hσ : Function.Injective σ)
    (hf : ∀ e, t e = s (σ e))
    (hconn : ∀ e f, Relation.ReflTransGen (fun e f => t e = s f) e f) :
    ∃ (M : ℕ) (P : ℕ → E), 0 < M ∧ (∀ i, P (i + M) = P i) ∧ (∀ i, t (P i) = s (P (i + 1))) ∧
      (∀ e, ∃ i < M, P i = e) ∧ (∀ i < M, ∀ j < M, P i = P j → i = j) := by
  obtain ⟨l, hl, hnd, hall, hch, hclosed⟩ := euler_list s t σ hσ hf hconn
  have hM : 0 < l.length := List.length_pos_iff.mpr hl
  refine ⟨l.length, fun i => l[i % l.length]'(Nat.mod_lt _ hM), hM, ?_, ?_, ?_, ?_⟩
  · intro i; simp
  · intro i
    by_cases h : i % l.length + 1 < l.length
    · have := hch.getElem (i % l.length) h
      have e : (i + 1) % l.length = i % l.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i % l.length + 1 % l.length)]
        · by_cases h1 : l.length = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < l.length)]
        · by_cases h1 : l.length = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < l.length)]; exact h
      simp only [e]; exact this
    · have hi : i % l.length = l.length - 1 := by have := Nat.mod_lt i hM; omega
      have e : (i + 1) % l.length = 0 := by
        have h1 := Nat.div_add_mod i l.length
        have : i + 1 = l.length * (i / l.length + 1) := by rw [mul_add, mul_one]; omega
        rw [this]; exact Nat.mul_mod_right _ _
      simp only [hi, e]
      apply hclosed
      · rw [List.getLast?_eq_some_getLast hl, List.getLast_eq_getElem]; rfl
      · rw [List.head?_eq_some_head hl, List.head_eq_getElem]; rfl
  · intro e
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall e)
    exact ⟨i, hi, by simp [Nat.mod_eq_of_lt hi]⟩
  · intro i hi j hj h
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h

end euler

end HP17
