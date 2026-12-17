/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:02:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonRealization
public import CatLib.FusionCategory.Frobenius.DiagramCriterion
public import CatLib.FusionCategory.Frobenius.TensorAxes

/-! # Matching the original tensor axes to the edges of a contraction

Distinct occurrences of an axis map to distinct edges, even for a
pair of equal colors. Padding with zero slots preserves this property.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
open scoped MonoidalCategory
open Function Bundle LocalTensor PlacePermutation TensorAxes
variable {I E : Type} {d : I → ℕ} (Y : ∀ i, Bundle C (Fin (d i)))
    (c : E → I) {s t : Finset I} (n : s → ℕ)

def Bundle.pull {T U : Type} (b : Bundle C T) (f : U → T) : Bundle C U :=
  ⟨b.tag,b.col ∘ f,b.row ∘ f⟩

abbrev Index (d : I → ℕ) (c : E → I) := Labels (fun e => Fin (d (c e)))

structure Ports (O : Finset E) where
  read : Index d c → Words (d ∘ Subtype.val) n
  edge : Edges n → E
  inj : Injective edge
  mem : ∀ a, edge a ∈ O
  card : O.card = ∑ i, n i
  test : ∀ (i : s) (j : Fin (n i)), (Y i.val).pull (fun x => read x i j) = port (fun e => Y (c e)) (edge ⟨i,j⟩)

namespace Ports
variable {V : Type} [Fintype V] {m : t → ℕ} (u : V → t → ℕ)
    (r : ∀ i, Fin (total u i) ≃ Fin (m i)) (a : V)

theorem pad_card (h : s ⊆ t) : ∑ i, pad n t i = ∑ i, n i := by
  symm
  refine Fintype.sum_of_injective (inc h) (fun _ _ e => Subtype.ext (congrArg (Subtype.val : t → I) e))
    _ _ ?_ ?_
  · intro j hj
    have he : j.val ∉ s := fun h' => hj ⟨⟨j.val,h'⟩,rfl⟩
    simp [pad,he]
  · intro i
    exact (pad_inc h n i).symm

theorem cast_read {l l' : t → ℕ} (e : l = l') (x : Words (d ∘ Subtype.val) l)
    (i : t) (j : Fin (l' i)) :
    (e ▸ x : Words (d ∘ Subtype.val) l') i j = x i (Fin.cast (congrFun e i).symm j) := by
  subst l'
  rfl

def atVertex (h : s ⊆ t) (hu : u a = pad n t) :
    Ports Y (fun e : Edges m => e.1.val) n (incident u r a) where
  read x := (padWord d h n).symm
    (hu ▸ readSlots (d ∘ Subtype.val) u r a x)
  edge z := edgeAt u r a (inc h z.1)
    (Fin.cast ((congrFun hu _).trans (pad_inc h n z.1)).symm z.2)
  inj := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain rfl : i = i' := Subtype.ext (congrArg (fun e : Edges m => e.1.val) he)
    have hh := (position u (inc h i)).injective
      ((r (inc h i)).injective (eq_of_heq (Sigma.mk.inj he).2))
    have hj := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hh).2)
    rw [show j = j' from Fin.ext hj]
  mem _ := edge_mem u r _ _ _
  card := by rw [incident_card,hu,pad_card n h]
  test := by
    intro i j
    have he (x : Index d (fun e : Edges m => e.1.val)) :
        ((padWord d h n).symm (hu ▸ readSlots (d ∘ Subtype.val) u r a x)) i j =
        x (edgeAt u r a (inc h i) (Fin.cast ((congrFun hu _).trans (pad_inc h n i)).symm j)) := by
      exact cast_read hu (readSlots (d ∘ Subtype.val) u r a x) (inc h i)
        (Fin.cast (pad_inc h n i).symm j)
    rw [funext he]
    rfl


variable {Y c n} {O : Finset E} [DecidableEq E]

theorem resize {U : Finset E} {D : E → Type} {Z : ∀ e, Bundle C (D e)}
    {a : Bundle C (Labels D)} (h : U = O) (ha : Built Z U a) : Built Z O a := h ▸ ha

theorem none (z : Ports Y c (s := s) (fun _ => 0) O) :
    O.card = 0 ∧ Built (fun e => Y (c e)) O Bundle.empty := by
  have h : O.card = 0 := by simp [z.card]
  exact ⟨h,by rw [Finset.card_eq_zero.mp h]; exact .empty⟩

theorem one (a : s) (z : Ports Y c (once a) O) :
    O.card = 1 ∧ Built (fun e => Y (c e)) O
      ((Y a.val).pull (fun x => singleIndex d a (z.read x))) := by
  have h : O.card = 1 := by simp [z.card,once]
  refine ⟨h,?_⟩
  change Built _ _ ((Y a.val).pull (fun x => z.read x a (first a)))
  rw [z.test]
  have he : {z.edge ⟨a,first a⟩} = O := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (z.mem _)) (by simp [h])
  exact resize he (.single _)

theorem two (a b : s) (z : Ports Y c (fun i => once a i + once b i) O) :
    O.card = 2 ∧ Built (fun e => Y (c e)) O
      (((Y a.val).pull (fun x => z.read x a (Fin.castAdd (once b a) (first a)))).prod
        ((Y b.val).pull (fun x => z.read x b (Fin.natAdd (once a b) (first b))))) := by
  have h : O.card = 2 := by simp [z.card,Finset.sum_add_distrib,once]
  refine ⟨h,?_⟩
  rw [z.test,z.test]
  let u : Edges (fun i => once a i + once b i) :=
    ⟨a,Fin.castAdd (once b a) (first a)⟩
  let v : Edges (fun i => once a i + once b i) :=
    ⟨b,Fin.natAdd (once a b) (first b)⟩
  have ne : z.edge u ≠ z.edge v := by
    intro he
    have he' := z.inj he
    obtain rfl : a = b := congrArg Sigma.fst he'
    have ht := congrArg (fun e : Edges (fun i => once a i + once a i) => e.2.val) he'
    simp [u,v,first,once] at ht
  have hd : Disjoint ({z.edge u} : Finset E) {z.edge v} := by simp [ne]
  have he : {z.edge u} ∪ {z.edge v} = O := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (Finset.singleton_subset_iff.mpr (z.mem _))
      (Finset.singleton_subset_iff.mpr (z.mem _))) (by rw [Finset.card_union_of_disjoint hd,h]; simp)
  exact resize he (.prod hd (.single _) (.single _))

end Ports
end CatLib.Frobenius.Contraction
