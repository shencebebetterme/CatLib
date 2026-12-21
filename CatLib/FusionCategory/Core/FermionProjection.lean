/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:34:27 +08:00
-/
module

public import CatLib.FusionCategory.Core.TannakianSelf
public import CatLib.FusionCategory.Core.MarkedScalars

/-! # Projection along a transparent fermion of the pointed part -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory subBraided
open FusionCenter PointedBraiding
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Inv" => invertibles k C
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

structure FermionComplement (S : ClosedSimpleClasses k C) (f : SimpleClass C) : Prop where
  le : S ≤ invertibles k C
  fermion : IsFermion f.rep
  central : (invertibles k C).centralizer.mem f
  join : S ⊔ (invertibles k C).centralizer = invertibles k C
  pair : ∀ i, (invertibles k C).centralizer.mem i ↔ i = fusionUnitClass k ∨ i = f

namespace FermionComplement
variable {S : ClosedSimpleClasses k C} {f : SimpleClass C} (h : FermionComplement S f)

def Lift (F X Y : C) : Prop := Nonempty (X ≅ Y) ∨ Nonempty (X ≅ Y ⊗ F)

include h
omit [CharZero k] in
theorem transparent {X : C} (i : IsTensorInvertible X) : Centralizes f.rep X :=
  h.central X (by rw [invertibles_property]; exact fun _ _ _ inc => inc _ i)

omit [CharZero k] in
theorem lift {G : Type} {Y : G → C}
    (cover : ∀ i, S.mem i → ∃ x, Nonempty (Y x ≅ i.rep))
    {X : C} (inv : IsTensorInvertible X) : ∃ x, Lift (k := k) f.rep X (Y x) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := inv.simple
  let i := SimpleClass.of X
  have m : (S ⊔ (Inv).centralizer).mem i := by
    rw [h.join]
    exact inv.of_iso (SimpleClass.repOfIso X).symm
  obtain ⟨a,b,ha,hb,p⟩ := (mem_sup_iff_simple_product _ _ i).mp m
  obtain ⟨x,⟨e⟩⟩ := cover a ha
  have ia : IsTensorInvertible a.rep := h.le ha
  have ib : IsTensorInvertible b.rep :=
    (show (Inv).centralizer ≤ (Inv) from le_sup_right.trans h.join.le) hb
  let := (ia.tensor ib).simple
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
  let := isIso_of_hom_simple hu
  let d : X ≅ a.rep ⊗ b.rep := (SimpleClass.repOfIso X).symm ≪≫ asIso u
  refine ⟨x,?_⟩
  rcases (h.pair b).mp hb with rfl | rfl
  · exact Or.inl ⟨d ≪≫ (e.symm ⊗ᵢ fusionUnitClassRepIso k) ≪≫ ρ_ _⟩
  · exact Or.inr ⟨d ≪≫ (e.symm ⊗ᵢ Iso.refl _)⟩

omit [CharZero k] in
theorem monodromy {X Y Z : C} (j : IsTensorInvertible Z) (p : Lift (k := k) f.rep X Y)
    {b : k} (d : (β_ Y Z).hom ≫ (β_ Z Y).hom = b • 𝟙 _) :
    (β_ X Z).hom ≫ (β_ Z X).hom = b • 𝟙 _ := by
  unfold Lift at p
  rcases p with e | e
  · exact double_iso e.some (Iso.refl _) d
  · exact double_iso e.some (Iso.refl _) (double_right d (h.transparent j))

theorem same_self {X Y : C} (i : IsTensorInvertible X) (j : IsTensorInvertible Y)
    (p : Lift (k := k) f.rep X Y) {z : kˣ} (a : (β_ X X).hom = (z : k) • 𝟙 _)
    (b : (β_ Y Y).hom = (z : k) • 𝟙 _) : Nonempty (X ≅ Y) := by
  refine p.resolve_right ?_
  rintro ⟨e⟩
  have neg : (β_ f.rep f.rep).hom = (-1 : k) • 𝟙 _ := by
    rw [neg_one_smul,h.fermion.crossing]
  have c : (β_ f.rep Y).hom ≫ (β_ Y f.rep).hom = (1 : k) • 𝟙 _ := by
    rw [one_smul]; exact h.transparent j
  have r := self_iso e (self_tensor _ _ _ _ _ b neg (crossing_of_double c))
  let := FusionCategory.simpleUnit (C := C) k
  let := (i.tensor i).simple
  have eq := smul_left_injective k (id_nonzero _) (a.symm.trans r)
  have eq' := mul_left_cancel₀ z.ne_zero ((mul_one (z : k)).trans
    (eq.trans (mul_one _)))
  norm_num at eq'

open AbelianThreeCocycle
theorem project {G : Type} [CommGroup G] (q : quadraticForms G kˣ) (Y : G → C)
    (inv : ∀ x, IsTensorInvertible (Y x))
    (cover : ∀ i, S.mem i → ∃ x, Nonempty (Y x ≅ i.rep))
    (self : ∀ x, (β_ (Y x) (Y x)).hom = (q.val x : k) • 𝟙 _)
    (dbl : ∀ x y, (β_ (Y x) (Y y)).hom ≫ (β_ (Y y) (Y x)).hom =
      (bilinear q x y : k) • 𝟙 _) (e : LinearBraidedEquivalence k C C) :
    ∃ g : G → G, (∀ x y, bilinear q (g x) (g y) = bilinear q x y) ∧
      ∀ x, q.val (g x) = q.val x → Nonempty (e.equiv.functor.obj (Y x) ≅ Y (g x)) := by
  let := FusionCategory.simpleUnit (C := C) k
  let Z x := e.equiv.functor.obj (Y x)
  have j (x) : IsTensorInvertible (Z x) := (inv x).map e.equiv.functor
  choose g p using fun x => h.lift cover (j x)
  refine ⟨g,?_,?_⟩
  · intro x y
    have r := h.monodromy (j y) (p x) (double_swap
      (h.monodromy (inv (g x)) (p y) (double_swap (dbl (g x) (g y)))))
    let := ((j x).tensor (j y)).simple
    exact Units.ext (smul_left_injective k (id_nonzero _)
      (r.symm.trans (double_map e.equiv.functor (dbl x y))))
  · intro x eq
    exact h.same_self (j x) (inv _) (p x) (self_map e.equiv.functor (self x))
      (by rw [self,eq])

end FermionComplement

end CatLib.ClosedSimpleClasses
