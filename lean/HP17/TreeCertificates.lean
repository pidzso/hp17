import HP17.TreeChecker

/-!
# Theorem B: the shipped certificates pass the verified checker

The eight files `certificates/tree_<n>_<d>.txt` are read at compile time (`include_str`), parsed
into a table from nodes to witnesses, and checked by `Tree.checkAll` with the span of Table 2 as
cap.  The evaluation is by `native_decide`.
-/

namespace HP17
namespace Tree

def keyOf (F : List Bool) (lo : ℤ) (s : List Sym) : String :=
  String.ofList (F.map fun b => if b then '*' else '.') ++ " " ++ toString lo ++ " " ++
    String.ofList (s.map fun
      | none => '*'
      | some l => Char.ofNat (48 + l))

def parseLine (line : String) : Option (String × Wit) :=
  match (line.splitOn " ").filter (· ≠ "") with
  | f :: lo :: st :: "C" :: i :: j :: [] =>
    match i.toInt?, j.toInt? with
    | some i, some j => some (f ++ " " ++ lo ++ " " ++ st, Wit.C i j)
    | _, _ => none
  | f :: lo :: st :: "W" :: w :: b =>
    some (f ++ " " ++ lo ++ " " ++ st,
      Wit.W (w.toList.map fun c => c.toNat - 48) (b.map fun x => (x.toInt?).getD 0))
  | _ => none

def table (txt : String) : Std.HashMap String Wit :=
  ((txt.replace "\r" "").splitOn "\n").foldl
    (fun m line => match parseLine line with
      | some (k, w) => m.insert k w
      | none => m) {}

/-- The certificate text `txt` closes every anchored tree for `(n, d)` within span `cap`. -/
def checkFile (n d cap : ℕ) (txt : String) : Bool :=
  let m := table txt
  checkAll n d (fun F lo s => m[keyOf F lo s]?) cap

def numLines (txt : String) : ℕ := (table txt).size

def cert_6_2_txt : String := include_str "../../certificates/tree_6_2.txt"
def cert_7_3_txt : String := include_str "../../certificates/tree_7_3.txt"
def cert_8_3_txt : String := include_str "../../certificates/tree_8_3.txt"
def cert_9_4_txt : String := include_str "../../certificates/tree_9_4.txt"
def cert_10_4_txt : String := include_str "../../certificates/tree_10_4.txt"
def cert_10_5_txt : String := include_str "../../certificates/tree_10_5.txt"
def cert_11_5_txt : String := include_str "../../certificates/tree_11_5.txt"
def cert_12_6_txt : String := include_str "../../certificates/tree_12_6.txt"

theorem cert_6_2 : checkFile 6 2 14 cert_6_2_txt = true := by native_decide
theorem cert_7_3 : checkFile 7 3 11 cert_7_3_txt = true := by native_decide
theorem cert_8_3 : checkFile 8 3 18 cert_8_3_txt = true := by native_decide
theorem cert_9_4 : checkFile 9 4 15 cert_9_4_txt = true := by native_decide
theorem cert_10_4 : checkFile 10 4 24 cert_10_4_txt = true := by native_decide
theorem cert_10_5 : checkFile 10 5 16 cert_10_5_txt = true := by native_decide
theorem cert_11_5 : checkFile 11 5 20 cert_11_5_txt = true := by native_decide
theorem cert_12_6 : checkFile 12 6 19 cert_12_6_txt = true := by native_decide

/-- Number of certified nodes in each file (the column "lines" of Table 2). -/
theorem cert_lines : [numLines cert_6_2_txt, numLines cert_7_3_txt, numLines cert_8_3_txt,
    numLines cert_9_4_txt, numLines cert_10_4_txt, numLines cert_10_5_txt, numLines cert_11_5_txt,
    numLines cert_12_6_txt] = [166, 120, 723, 702, 7439, 981, 4666, 5933] := by native_decide

/-! Controls: the check fails with a smaller cap (the spans of Table 2 are attained), without
the certificate, and when one line of the `(7,3)` certificate is removed. -/

theorem control_span : [checkFile 6 2 13 cert_6_2_txt, checkFile 7 3 10 cert_7_3_txt,
    checkFile 8 3 17 cert_8_3_txt, checkFile 9 4 14 cert_9_4_txt, checkFile 10 4 23 cert_10_4_txt,
    checkFile 10 5 15 cert_10_5_txt, checkFile 11 5 19 cert_11_5_txt,
    checkFile 12 6 18 cert_12_6_txt] = List.replicate 8 false := by native_decide

theorem control_empty : checkFile 7 3 11 "" = false := by native_decide

theorem control_line_removed :
    checkFile 7 3 11 ("\n".intercalate (((cert_7_3_txt.replace "\r" "").splitOn "\n").eraseIdx 22))
      = false := by native_decide

variable {a L : ℕ} {u : ℤ → Option (Fin a)}

theorem no_upcycle_6_2 (ha : 2 ≤ a) (h : IsUpcycle 6 a L u) (hd : ∀ i, wildcards u 6 i = 2) :
    False := tree_sound cert_6_2 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_7_3 (ha : 2 ≤ a) (h : IsUpcycle 7 a L u) (hd : ∀ i, wildcards u 7 i = 3) :
    False := tree_sound cert_7_3 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_8_3 (ha : 2 ≤ a) (h : IsUpcycle 8 a L u) (hd : ∀ i, wildcards u 8 i = 3) :
    False := tree_sound cert_8_3 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_9_4 (ha : 2 ≤ a) (h : IsUpcycle 9 a L u) (hd : ∀ i, wildcards u 9 i = 4) :
    False := tree_sound cert_9_4 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_10_4 (ha : 2 ≤ a) (h : IsUpcycle 10 a L u) (hd : ∀ i, wildcards u 10 i = 4) :
    False := tree_sound cert_10_4 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_10_5 (ha : 2 ≤ a) (h : IsUpcycle 10 a L u) (hd : ∀ i, wildcards u 10 i = 5) :
    False := tree_sound cert_10_5 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_11_5 (ha : 2 ≤ a) (h : IsUpcycle 11 a L u) (hd : ∀ i, wildcards u 11 i = 5) :
    False := tree_sound cert_11_5 (by norm_num) (by norm_num) (by norm_num) ha h hd
theorem no_upcycle_12_6 (ha : 2 ≤ a) (h : IsUpcycle 12 a L u) (hd : ∀ i, wildcards u 12 i = 6) :
    False := tree_sound cert_12_6 (by norm_num) (by norm_num) (by norm_num) ha h hd

/-- **Theorem B.** For every alphabet with at least two letters there is no upcycle with window
length `n` and `d` wildcards in every window, for the eight pairs `(n, d)` of the theorem. -/
theorem theorem_B {n d : ℕ}
    (hnd : (n, d) ∈ [(6, 2), (7, 3), (8, 3), (9, 4), (10, 4), (10, 5), (11, 5), (12, 6)])
    (ha : 2 ≤ a) (h : IsUpcycle n a L u) (hd : ∀ i, wildcards u n i = d) : False := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_upcycle_6_2 ha h hd
  · exact no_upcycle_7_3 ha h hd
  · exact no_upcycle_8_3 ha h hd
  · exact no_upcycle_9_4 ha h hd
  · exact no_upcycle_10_4 ha h hd
  · exact no_upcycle_10_5 ha h hd
  · exact no_upcycle_11_5 ha h hd
  · exact no_upcycle_12_6 ha h hd

end Tree
end HP17

#print axioms HP17.Tree.tree_sound
#print axioms HP17.Tree.theorem_B
#print axioms HP17.Tree.control_line_removed
