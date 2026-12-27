/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:47:16 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Adjoin

/-! # Deleting the last labelled point

For a geometric braid fixing the last label, the first points form an unordered
loop. This extends deletion on pure braids and permits conjugation by arbitrary
braids on the first strands.
-/

@[expose] public section

open Equiv Function MulOpposite CatLib.ArtinBraid
open Path.Homotopic.Quotient renaming mk → pathClass

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ}

@[simp] lemma extend_one : extend (1 : Perm (Fin n)) = 1 := by
  ext1 k
  induction k using Fin.lastCases <;> simp

lemma extend_mul (p q : Perm (Fin n)) : extend (p * q) = extend p * extend q := by
  ext1 k
  induction k using Fin.lastCases <;> simp

lemma init_relabel (p : Perm (Fin n)) (y : Ordered (n+1)) :
    init (relabel (extend p) y) = relabel p (init y) := by
  apply Subtype.ext
  funext k
  change y.val (extend p k.castSucc) = y.val (p k).castSucc
  rw [extend_castSucc]

def firstPoints (n : ℕ) : C(Ordered (n+1),Unordered n) :=
  ⟨sort ∘ init,continuous_sort.comp continuous_init⟩

lemma first_origin (n : ℕ) : firstPoints n (origin (n+1)).val = base n :=
  (origin n).property

lemma first_endpoint {a : Fiber (n+1)} {p : Perm (Fin n)} (ha : labels a = extend p) :
    firstPoints n a.val = base n := by
  change sort (init _) = _
  rw [← relabel_labels a,ha,init_relabel,sort_relabel]
  exact first_origin n

def forgetLast (a : StrandClass (n+1)) (ha : firstPoints n a.endpoint.val = base n) : Loops n :=
  op (FundamentalGroup.fromPath ((a.path.map (firstPoints n)).cast (first_origin n).symm ha.symm))

def Erases (a : StrandClass (n+1)) (x : Loops n) : Prop :=
  ∃ (p : Perm (Fin n)) (h : labels a.endpoint = extend p), forgetLast a (first_endpoint h) = x

variable {a b : StrandClass (n+1)} {x y : Loops n}

theorem Erases.unique (hx : Erases a x) (hy : Erases a y) : x = y := by
  obtain ⟨_,_,rfl⟩ := hx
  obtain ⟨_,_,rfl⟩ := hy
  rfl

theorem Erases.mul (hx : Erases a x) (hy : Erases b y) : Erases (a * b) (x * y) := by
  obtain ⟨a,rfl⟩ := Strands.mkClass_surjective a
  obtain ⟨b,rfl⟩ := Strands.mkClass_surjective b
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  rw [← Strands.mkClass_stack]
  change labels a.endpoint = _ at hp
  change labels b.endpoint = _ at hq
  have he : labels (a.stack b).endpoint = extend (q * p) := by
    rw [labels_stack,hp,hq,extend_mul]
  refine ⟨q * p,he,?_⟩
  let d (r : Strands (n+1)) (h : firstPoints n r.endpoint.val = base n) :=
    (r.path.map (firstPoints n).continuous).cast (first_origin n).symm h.symm
  apply congrArg loop (a₁ := d (a.stack b) (first_endpoint he))
    (a₂ := (d a (first_endpoint hp)).trans (d b (first_endpoint hq)))
  ext1
  funext t
  change sort (init ((a.path.trans _) t)) = _
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · change sort (init (relabel (labels a.endpoint) (b.path _))) = _
    rw [hp,init_relabel,sort_relabel]
    rfl

theorem erases_pure (a : PureLoops (n+1)) : Erases (toStrands _ a) (forget n (eraseStrand n a)) := by
  obtain ⟨p,rfl⟩ := op_surjective a
  induction p using loop_induction with
  | mk γ =>
    have h : labels (origin (n+1)) = extend 1 := by rw [extend_one];exact labels_relabel _ rfl
    refine ⟨1,h,?_⟩
    change _ = forget n (op (FundamentalGroup.mapOfEq (initMap n) (initMap_orderedBase n) _))
    rw [FundamentalGroup.mapOfEq_apply]
    rfl

def Strands.adjoin (a : Strands n) : Strands (n+1) where
  endpoint :=
    ⟨relabel (extend (labels a.endpoint)) (origin (n+1)).val,
      (sort_relabel _ _).trans (origin _).property⟩
  path := (a.path.map (adjoinRight n).continuous).cast (adjoinRight_origin n).symm (by
    change relabel _ (origin (n+1)).val = adjoinRight _ a.endpoint.val
    rw [← adjoinRight_origin, ← adjoinRight_relabel,relabel_labels])

theorem Strands.adjoin_forget (a : Strands n) :
    loop a.adjoin.forget = adjoinLoops n (loop a.forget) := by
  apply unop_injective
  change _ = FundamentalGroup.mapOfEq (PlaneConfiguration.adjoin n) _ _
  rw [FundamentalGroup.mapOfEq_apply]
  exact CategoryTheory.End.ext (congrArg pathClass
    (Path.ext (funext fun t => (adjoinRight_sort (a.path t)).symm)))

theorem erases_adjoin (x : Loops n) :
    Erases (strandMulEquiv _ (adjoinLoops _ x)) x := by
  obtain ⟨a,ha⟩ := Strands.mkClass_surjective (strandMulEquiv n x)
  obtain rfl : x = loop a.forget :=
    ((strandMulEquiv n).symm_apply_apply x).symm.trans (congrArg (strandMulEquiv n).symm ha.symm)
  have h : strandMulEquiv _ (adjoinLoops n (loop a.forget)) = a.adjoin.mkClass := by
    rw [← a.adjoin_forget]
    exact (strandEquiv _).left_inv a.adjoin.mkClass
  rw [h]
  refine ⟨labels a.endpoint,labels_relabel _ rfl,?_⟩
  apply unop_injective
  apply CategoryTheory.End.ext
  exact congrArg pathClass (Path.ext (funext fun t =>
    congrArg sort (show init (adjoinRight _ (a.path t)) = a.path t from
      Subtype.ext (Fin.init_snoc (α := fun _ => ℂ) _ _))))

end
end CatLib.PlaneConfiguration
