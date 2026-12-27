/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, RAM/WordProgram, RAM/WordProgram/Basic.
-/
module

public import CatLib.Computability.RAM.Code

@[expose] public section

/-!
# The program for the word problem of the braid groups

The statements, in the language of `CatLib.Computability.RAM.Code`, of Thurston's algorithm for the
word problem of the braid groups, in the form of `CatLib.BraidGroup.Garside.WordAlgorithm`. Only the
text of the program is here; that it computes the functions of that file, and how long it runs,
is proved in the files `CatLib.BraidGroup.WordProgram.*`.

## Variables

`0`: the number `n` of strands; `1`: the length of the word; `2`: the answer; `3`: the number
of letters still to be read; `4`: the number `m` of inverse letters read; `5`: the number of
factors; `6`: the index of the letter; `7`: the letter; `8`: the number of a factor; `9`: the
place of a factor in the array of factors; `10`, `22`: counters; `11`, `12`, `23`, `24`:
values in transit; `13`: the width of the blocks of a pass; `14`, `15`, `16`: the bounds of two
adjacent blocks; `17`, `18`, `19`: the places reached in the two blocks and in their merge;
`20`, `21`: the least first key and the greatest second key of the entries taken from the
high block; `25`: whether the next entry comes from the high block; `26`, `27`: the sign and
the shift of the table of a letter.

## Arrays

`0`: the letters of the word; `1`: the tables of the factors, one after the other; `2`, `3`:
the two columns of keys that are sorted, which hold the table of the simple braid that is
pushed through the factors and an inverse table; `4`, `5`: the merge of two blocks; `6`, `7`:
the greatest first keys and the least second keys of the ends of the low block.
-/

namespace CatLib.RAM.WordProgram

open CatLib.RAM

/-- From the letter in the variable `7` and the number `m` in the variable `4`: the index of
the letter, exchanged with `n - 2 - j` when `m` is odd, goes to the variable `6`; the sign and
the shift of its table go to the variables `26` and `27`; an inverse letter adds one to `m`. -/
def decode : Stmt :=
  Stmt.block [
    Stmt.ite Cmp.gt (Atom.var 7) (Atom.const 0)
      (Stmt.op 6 Op.sub (Atom.var 7) (Atom.const 1))
      (Stmt.block [Stmt.op 6 Op.sub (Atom.const 0) (Atom.var 7),
        Stmt.op 6 Op.sub (Atom.var 6) (Atom.const 1)]),
    Stmt.op 11 Op.div (Atom.var 4) (Atom.const 2),
    Stmt.op 11 Op.mul (Atom.var 11) (Atom.const 2),
    Stmt.ite Cmp.ne (Atom.var 11) (Atom.var 4)
      (Stmt.block [Stmt.op 12 Op.sub (Atom.var 0) (Atom.const 2),
        Stmt.op 6 Op.sub (Atom.var 12) (Atom.var 6)])
      Stmt.skip,
    Stmt.ite Cmp.gt (Atom.var 7) (Atom.const 0)
      (Stmt.block [Stmt.set 26 (Atom.const 1), Stmt.set 27 (Atom.const 0)])
      (Stmt.block [Stmt.set 26 (Atom.const (-1)),
        Stmt.op 27 Op.sub (Atom.var 0) (Atom.const 1),
        Stmt.op 4 Op.add (Atom.var 4) (Atom.const 1)])]

/-- The table of the letter with the index in the variable `6`, the sign in `26` and the shift
in `27` is written to the array `2`: the entry `p` is `sign * p + shift`, except that the
entries `j` and `j + 1` are exchanged. -/
def fillLetter : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.mul (Atom.var 10) (Atom.var 26),
      Stmt.op 11 Op.add (Atom.var 11) (Atom.var 27),
      Stmt.store 2 (Atom.var 10) (Atom.var 11),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
    Stmt.op 11 Op.add (Atom.var 6) (Atom.const 1),
    Stmt.op 12 Op.mul (Atom.var 11) (Atom.var 26),
    Stmt.op 12 Op.add (Atom.var 12) (Atom.var 27),
    Stmt.store 2 (Atom.var 6) (Atom.var 12),
    Stmt.op 12 Op.mul (Atom.var 6) (Atom.var 26),
    Stmt.op 12 Op.add (Atom.var 12) (Atom.var 27),
    Stmt.store 2 (Atom.var 11) (Atom.var 12)]

/-- The inverse of the table of the factor at the place in the variable `9` is written to the
array `3`. -/
def invFactor : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
      Stmt.load 12 1 (Atom.var 11),
      Stmt.store 3 (Atom.var 12) (Atom.var 10),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- The array `2` is copied to the factor at the place in the variable `9`. -/
def storeFactor : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
      Stmt.load 12 2 (Atom.var 10),
      Stmt.store 1 (Atom.var 11) (Atom.var 12),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- The inverse of the table in the array `3` is written to the array `2`. -/
def invCarry : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.load 12 3 (Atom.var 10),
      Stmt.store 2 (Atom.var 12) (Atom.var 10),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- For the low block between the places in the variables `14` and `15`: the greatest first
key and the least second key from each place of the block to its end are written to the arrays
`6` and `7`. -/
def suffixKeys : Stmt :=
  Stmt.block [
    Stmt.op 22 Op.sub (Atom.var 15) (Atom.const 1),
    Stmt.load 11 2 (Atom.var 22),
    Stmt.store 6 (Atom.var 22) (Atom.var 11),
    Stmt.load 12 3 (Atom.var 22),
    Stmt.store 7 (Atom.var 22) (Atom.var 12),
    Stmt.loop Cmp.gt (Atom.var 22) (Atom.var 14) (Stmt.block [
      Stmt.op 22 Op.sub (Atom.var 22) (Atom.const 1),
      Stmt.load 23 2 (Atom.var 22),
      Stmt.ite Cmp.gt (Atom.var 23) (Atom.var 11) (Stmt.set 11 (Atom.var 23)) Stmt.skip,
      Stmt.store 6 (Atom.var 22) (Atom.var 11),
      Stmt.load 24 3 (Atom.var 22),
      Stmt.ite Cmp.lt (Atom.var 24) (Atom.var 12) (Stmt.set 12 (Atom.var 24)) Stmt.skip,
      Stmt.store 7 (Atom.var 22) (Atom.var 12)])]

/-- The test of a round of the merge: the variable `25`, which holds `0`, becomes `1` when the
high block is not used up and either the low block is used up or the test of the merge holds
for the keys of the ends of the low block. -/
def mergeTest : Stmt :=
  Stmt.ite Cmp.lt (Atom.var 18) (Atom.var 16)
    (Stmt.ite Cmp.lt (Atom.var 17) (Atom.var 15)
      (Stmt.block [
        Stmt.load 11 6 (Atom.var 17),
        Stmt.ite Cmp.le (Atom.var 11) (Atom.var 20)
          (Stmt.block [
            Stmt.load 12 7 (Atom.var 17),
            Stmt.ite Cmp.le (Atom.var 21) (Atom.var 12) (Stmt.set 25 (Atom.const 1))
              Stmt.skip])
          Stmt.skip])
      (Stmt.set 25 (Atom.const 1)))
    Stmt.skip

/-- The move of a round of the merge: the next entry of the high block, when the variable `25`
holds `1`, or of the low block otherwise, is copied to the arrays `4` and `5`; after an entry of
the high block, the least first key and the greatest second key take the next entry of the high
block into account. -/
def mergeTake : Stmt :=
  Stmt.ite Cmp.eq (Atom.var 25) (Atom.const 1)
    (Stmt.block [
      Stmt.load 11 2 (Atom.var 18),
      Stmt.store 4 (Atom.var 19) (Atom.var 11),
      Stmt.load 12 3 (Atom.var 18),
      Stmt.store 5 (Atom.var 19) (Atom.var 12),
      Stmt.op 18 Op.add (Atom.var 18) (Atom.const 1),
      Stmt.ite Cmp.lt (Atom.var 18) (Atom.var 16)
        (Stmt.block [
          Stmt.load 11 2 (Atom.var 18),
          Stmt.ite Cmp.lt (Atom.var 11) (Atom.var 20) (Stmt.set 20 (Atom.var 11)) Stmt.skip,
          Stmt.load 12 3 (Atom.var 18),
          Stmt.ite Cmp.gt (Atom.var 12) (Atom.var 21) (Stmt.set 21 (Atom.var 12)) Stmt.skip])
        Stmt.skip])
    (Stmt.block [
      Stmt.load 11 2 (Atom.var 17),
      Stmt.store 4 (Atom.var 19) (Atom.var 11),
      Stmt.load 12 3 (Atom.var 17),
      Stmt.store 5 (Atom.var 19) (Atom.var 12),
      Stmt.op 17 Op.add (Atom.var 17) (Atom.const 1)])

/-- One round of the merge: the next entry, from the high block when the test of the merge
holds or the low block is used up, from the low block otherwise, is copied to the arrays `4`
and `5`. -/
def mergeRound : Stmt :=
  Stmt.block [
    Stmt.set 25 (Atom.const 0),
    mergeTest,
    mergeTake,
    Stmt.op 19 Op.add (Atom.var 19) (Atom.const 1)]

/-- The start of the merge: the places in the two blocks and in the merge, and the keys of the
first entry of the high block. -/
def mergeInit : Stmt :=
  Stmt.block [
    Stmt.set 17 (Atom.var 14),
    Stmt.set 18 (Atom.var 15),
    Stmt.set 19 (Atom.var 14),
    Stmt.load 20 2 (Atom.var 15),
    Stmt.load 21 3 (Atom.var 15)]

/-- The merge of the low block from `14` to `15` and the high block from `15` to `16`, into the
arrays `4` and `5`. -/
def mergeBlocks : Stmt :=
  Stmt.block [mergeInit, Stmt.loop Cmp.lt (Atom.var 19) (Atom.var 16) mergeRound]

/-- The merged entries between the places in the variables `14` and `16` are copied back from
the arrays `4` and `5` to the arrays `2` and `3`. -/
def copyBack : Stmt :=
  Stmt.block [
    Stmt.set 22 (Atom.var 14),
    Stmt.loop Cmp.lt (Atom.var 22) (Atom.var 16) (Stmt.block [
      Stmt.load 11 4 (Atom.var 22),
      Stmt.store 2 (Atom.var 22) (Atom.var 11),
      Stmt.load 12 5 (Atom.var 22),
      Stmt.store 3 (Atom.var 22) (Atom.var 12),
      Stmt.op 22 Op.add (Atom.var 22) (Atom.const 1)])]

/-- One pass of the sort, with blocks of the width in the variable `13`. -/
def sortPass : Stmt :=
  Stmt.block [
    Stmt.set 14 (Atom.const 0),
    Stmt.set 15 (Atom.var 13),
    Stmt.loop Cmp.lt (Atom.var 15) (Atom.var 0) (Stmt.block [
      Stmt.op 16 Op.add (Atom.var 15) (Atom.var 13),
      Stmt.ite Cmp.gt (Atom.var 16) (Atom.var 0) (Stmt.set 16 (Atom.var 0)) Stmt.skip,
      suffixKeys,
      mergeBlocks,
      copyBack,
      Stmt.set 14 (Atom.var 16),
      Stmt.op 15 Op.add (Atom.var 14) (Atom.var 13)])]

/-- The sort of the pairs of keys in the arrays `2` and `3`. -/
def sortKeys : Stmt :=
  Stmt.block [
    Stmt.set 13 (Atom.const 1),
    Stmt.loop Cmp.lt (Atom.var 13) (Atom.var 0) (Stmt.block [
      sortPass,
      Stmt.op 13 Op.mul (Atom.var 13) (Atom.const 2)])]

/-- The simple braid with its table in the array `2` is pushed through the factors, and what
is left of it becomes a new last factor. -/
def cascade : Stmt :=
  Stmt.block [
    Stmt.set 8 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 8) (Atom.var 5) (Stmt.block [
      Stmt.op 9 Op.mul (Atom.var 8) (Atom.var 0),
      invFactor,
      sortKeys,
      storeFactor,
      invCarry,
      Stmt.op 8 Op.add (Atom.var 8) (Atom.const 1)]),
    Stmt.op 9 Op.mul (Atom.var 5) (Atom.var 0),
    storeFactor,
    Stmt.op 5 Op.add (Atom.var 5) (Atom.const 1)]

/-- The letters are read from the right, and each is pushed through the factors. -/
def readWord : Stmt :=
  Stmt.block [
    Stmt.set 4 (Atom.const 0),
    Stmt.set 5 (Atom.const 0),
    Stmt.set 3 (Atom.var 1),
    Stmt.loop Cmp.gt (Atom.var 3) (Atom.const 0) (Stmt.block [
      Stmt.op 3 Op.sub (Atom.var 3) (Atom.const 1),
      Stmt.load 7 0 (Atom.var 3),
      decode,
      fillLetter,
      cascade])]

/-- The answer: `1` when the first `m` factors have the table of the reversal and the others
the table of the identity, `0` otherwise. -/
def checkFactors : Stmt :=
  Stmt.block [
    Stmt.set 2 (Atom.const 1),
    Stmt.set 8 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 8) (Atom.var 5) (Stmt.block [
      Stmt.op 9 Op.mul (Atom.var 8) (Atom.var 0),
      Stmt.set 10 (Atom.const 0),
      Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
        Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
        Stmt.load 12 1 (Atom.var 11),
        Stmt.ite Cmp.lt (Atom.var 8) (Atom.var 4)
          (Stmt.block [Stmt.op 23 Op.sub (Atom.var 0) (Atom.const 1),
            Stmt.op 23 Op.sub (Atom.var 23) (Atom.var 10)])
          (Stmt.set 23 (Atom.var 10)),
        Stmt.ite Cmp.ne (Atom.var 12) (Atom.var 23) (Stmt.set 2 (Atom.const 0)) Stmt.skip,
        Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
      Stmt.op 8 Op.add (Atom.var 8) (Atom.const 1)])]

/-- The whole program: from `n` in the variable `0`, the length of the word in the variable
`1` and its letters in the array `0`, to the answer in the variable `2`. -/
def main : Stmt :=
  Stmt.seq readWord checkFactors

end CatLib.RAM.WordProgram

/-!
# Vocabulary for the verification of the word problem program

The predicates in which the pieces of the program of `CatLib.BraidGroup.WordProgram` are
specified: capacities that suffice for its arrays, an array that holds a list from some place
on, two states that differ only in given variables and arrays, and a statement that runs within
a given time to a state with a given property, with the rules for sequences and loops in this
form.
-/

namespace CatLib.RAM.WordProgram

open CatLib.RAM

/-- The capacities `cap` of the arrays suffice for `n` strands and a word of length `L`: `L`
letters in the array `0`, `L` tables of `n` entries in the array `1`, and `n` entries in each
of the arrays `2` to `7`. -/
structure Fits (n L : ℕ) (cap : ℕ → ℕ) : Prop where
  letters : L ≤ cap 0
  factors : L * n ≤ cap 1
  keys : ∀ r, 2 ≤ r → r < 8 → n ≤ cap r

/-- The array `r` of the state `s` holds the list `l` from the place `o` on. -/
def Holds (s : Store) (r o : ℕ) (l : List ℤ) : Prop :=
  ∀ i, i < l.length → s.arr r (o + i) = l.getD i 0

/-- The states `s` and `s'` have the same values of the variables outside the list `vs` and
the same contents of the arrays outside the list `rs`. -/
structure Frame (vs rs : List ℕ) (s s' : Store) : Prop where
  var : ∀ v, v ∉ vs → s'.var v = s.var v
  arr : ∀ r, r ∉ rs → s'.arr r = s.arr r

/-- A state differs from itself in nothing. -/
theorem Frame.refl (vs rs : List ℕ) (s : Store) : Frame vs rs s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two changes within a frame, one after the other, stay within the frame. -/
theorem Frame.trans {vs rs : List ℕ} {s s' s'' : Store} (h : Frame vs rs s s')
    (h' : Frame vs rs s' s'') : Frame vs rs s s'' :=
  ⟨fun v hv => (h'.1 v hv).trans (h.1 v hv), fun r hr => (h'.2 r hr).trans (h.2 r hr)⟩

/-- A frame may be enlarged by further variables and arrays. -/
theorem Frame.mono {vs vs' rs rs' : List ℕ} {s s' : Store} (h : Frame vs rs s s')
    (hv : ∀ v, v ∈ vs → v ∈ vs') (hr : ∀ r, r ∈ rs → r ∈ rs') : Frame vs' rs' s s' :=
  ⟨fun v hv' => h.1 v fun h' => hv' (hv v h'), fun r hr' => h.2 r fun h' => hr' (hr r h')⟩

/-- An assignment to a listed variable stays within the frame. -/
theorem Frame.setVar {vs rs : List ℕ} {s s' : Store} (h : Frame vs rs s s') {x : ℕ}
    (hx : x ∈ vs) (v : ℤ) : Frame vs rs s (s'.setVar x v) := by
  refine ⟨fun y hy => ?_, fun r hr => ?_⟩
  · have : y ≠ x := fun e => hy (e ▸ hx)
    rw [Store.setVar_var_ne _ _ this, h.1 y hy]
  · rw [Store.setVar_arr, h.2 r hr]

/-- A write to a listed array stays within the frame. -/
theorem Frame.setArr {vs rs : List ℕ} {s s' : Store} (h : Frame vs rs s s') {r : ℕ}
    (hr : r ∈ rs) (i : ℕ) (v : ℤ) : Frame vs rs s (s'.setArr r i v) := by
  refine ⟨fun y hy => ?_, fun r' hr' => ?_⟩
  · rw [Store.setArr_var, h.1 y hy]
  · have : r' ≠ r := fun e => hr' (e ▸ hr)
    funext i'
    rw [Store.setArr_arr_ne_arr _ _ _ _ this, h.2 r' hr']

/-- An array holds a list as soon as it agrees, at the places of the list, with an array that
holds it. -/
theorem Holds.congr {s s' : Store} {r o : ℕ} {l : List ℤ} (h : Holds s r o l)
    (h' : ∀ i, i < l.length → s'.arr r (o + i) = s.arr r (o + i)) : Holds s' r o l :=
  fun i hi => (h' i hi).trans (h i hi)

/-- An array outside a frame holds the same lists before and after. -/
theorem Holds.of_frame {vs rs : List ℕ} {s s' : Store} {r o : ℕ} {l : List ℤ}
    (h : Holds s r o l) (hf : Frame vs rs s s') (hr : r ∉ rs) : Holds s' r o l :=
  h.congr fun i _ => by rw [hf.2 r hr]

/-- The array `1` of the state `s` holds the tables `fs`, of `n` entries each, one after the
other. -/
def HoldsFactors (s : Store) (n : ℕ) (fs : List (List ℤ)) : Prop :=
  ∀ q (hq : q < fs.length), Holds s 1 (q * n) fs[q]

/-- The entries of an array that holds a list of bounded numbers are bounded. -/
theorem Holds.natAbs_le {s : Store} {r o : ℕ} {l : List ℤ} {B : ℕ} (h : Holds s r o l)
    (hB : ∀ v ∈ l, v.natAbs ≤ B) {i : ℕ} (hi : i < l.length) : (s.arr r (o + i)).natAbs ≤ B := by
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hB _ (List.getElem_mem hi)

end CatLib.RAM.WordProgram

namespace CatLib.RAM

/-- The entries of the arrays after a write. -/
theorem Store.setArr_arr_ite (s : Store) (r i r' i' : ℕ) (v : ℤ) :
    (s.setArr r i v).arr r' i' = if r' = r ∧ i' = i then v else s.arr r' i' := rfl

/-- The values of the variables after an assignment. -/
theorem Store.setVar_var_ite (s : Store) (x y : ℕ) (v : ℤ) :
    (s.setVar x v).var y = if y = x then v else s.var y := rfl

/-- The statement `c` runs from the state `s` within `T` instructions to a state that
satisfies `Q`. -/
def Runs (B : ℕ) (cap : ℕ → ℕ) (c : Stmt) (s : Store) (T : ℕ) (Q : Store → Prop) : Prop :=
  ∃ s' t, Run B cap c s t s' ∧ t ≤ T ∧ Q s'

variable {B : ℕ} {cap : ℕ → ℕ}

/-- The time bound of a run may be raised and the property of its final state weakened. -/
theorem Runs.weaken {c : Stmt} {s : Store} {T T' : ℕ} {Q Q' : Store → Prop}
    (h : Runs B cap c s T Q) (hT : T ≤ T') (hQ : ∀ s', Q s' → Q' s') : Runs B cap c s T' Q' := by
  obtain ⟨s', t, h1, h2, h3⟩ := h
  exact ⟨s', t, h1, h2.trans hT, hQ s' h3⟩

/-- The rule for a sequence: the times add up. -/
theorem Runs.seq {c₁ c₂ : Stmt} {s : Store} {T₁ T₂ : ℕ} {Q R : Store → Prop}
    (h : Runs B cap c₁ s T₁ Q) (h' : ∀ s', Q s' → Runs B cap c₂ s' T₂ R) :
    Runs B cap (Stmt.seq c₁ c₂) s (T₁ + T₂) R := by
  obtain ⟨s₁, t₁, h1, h2, h3⟩ := h
  obtain ⟨s₂, t₂, h1', h2', h3'⟩ := h' s₁ h3
  exact ⟨s₂, t₁ + t₂, Run.seq h1 h1', Nat.add_le_add h2 h2', h3'⟩

/-- The empty statement runs in no time. -/
theorem Runs.skip {s : Store} {Q : Store → Prop} (h : Q s) : Runs B cap Stmt.skip s 0 Q :=
  ⟨s, 0, Run.skip, le_rfl, h⟩

/-- A statement without loops runs to its final state as soon as its side conditions hold. -/
theorem Runs.of_ok (c : Stmt) {s : Store} {Q : Store → Prop} (hok : c.ok B cap s)
    (hQ : Q (c.post s)) : Runs B cap c s c.maxCost Q := by
  obtain ⟨t, h1, h2⟩ := c.exists_runs_of_ok s hok
  exact ⟨c.post s, t, h1, h2, hQ⟩

/-- The rule for a loop that makes `N` rounds of at most `T` instructions each, with an
invariant indexed by the number of rounds made. -/
theorem Runs.loop {c : Cmp} {a b : Atom} {body : Stmt} (Inv : ℕ → Store → Prop) (N T : ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s →
      c.eval (a.eval s) (b.eval s) = true ∧ Runs B cap body s T (Inv (i + 1)))
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) {s : Store} (h0 : Inv 0 s) :
    Runs B cap (Stmt.loop c a b body) s (N * (T + 2) + 1) (Inv N) :=
  Run.loop_count_le Inv N T hbody hexit s h0

/-- The rule for a loop that makes `N` rounds, the round `i` of at most `cost i`
instructions. -/
theorem Runs.loop_sum {c : Cmp} {a b : Atom} {body : Stmt} (Inv : ℕ → Store → Prop) (N : ℕ)
    (cost : ℕ → ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s →
      c.eval (a.eval s) (b.eval s) = true ∧ Runs B cap body s (cost i) (Inv (i + 1)))
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) {s : Store} (h0 : Inv 0 s) :
    Runs B cap (Stmt.loop c a b body) s ((∑ i ∈ Finset.range N, (cost i + 2)) + 1) (Inv N) :=
  Run.loop_count Inv N cost hbody hexit s h0

end CatLib.RAM
