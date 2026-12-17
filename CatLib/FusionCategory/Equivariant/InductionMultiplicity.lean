/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:41:02 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.RestrictedInduction
public import CatLib.CategoryTheory.Linear.HomTrace

/-! # Multiplicities in induction with prescribed equivariance -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)
variable [Fintype G]
local notation "Ind" => induction G C

theorem comp_traceMap {X Y : D} (x : T.E X.obj) (y : T.objects Y) (f : Y ⟶ X) :
    f ≫ T.traceMap (X := X) x = (Fintype.card T.H : k) • f := by
  obtain ⟨y,hy⟩ := y
  apply Hom.ext
  rw [comp_hom,smul_hom]
  simp only [traceMap,Preadditive.comp_sum]
  rw [Nat.cast_smul_eq_nsmul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro h _
  apply (cancel_epi (Y.u h.val).hom).mp
  rw [← Category.assoc,f.comm,Category.assoc,T.u_difference,
    ← T.natural h.property y x,← hy h.val h.property,f.comm]

/-- A compatible subobject containing the sum's image sees exactly the
same maps from compatible objects as the full induced object does. -/
theorem hom_finrank_image [CharZero k] {X Y Z : D} (x : T.E X.obj) (z : T.objects Z)
    (p : X ⟶ Y) (i : Y ⟶ X) [Mono i] (e : p ≫ i = T.traceMap (X := X) x) :
    Module.finrank k (Z ⟶ Y) = Module.finrank k (Z ⟶ X) := by
  refine (LinearEquiv.ofBijective (Linear.rightComp k Z i) ⟨?_,?_⟩).finrank_eq
  · exact fun _ _ h => (cancel_mono i).mp h
  intro f
  refine ⟨(Fintype.card T.H : k)⁻¹ • (f ≫ p),?_⟩
  change _ ≫ i = f
  rw [Linear.smul_comp,Category.assoc,e,T.comp_traceMap k x z,
    inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

variable {A : C} (a : T.E A)
local notation "U" => Functor.obj (induction G C) A

/-- On every multiplicity space only the identity contributes to the
trace of the sum, since the other elements move every diagonal block. -/
theorem trace_induced (B : C) :
    homTrace k B (U).obj (T.traceMap (X := U) (T.induced_mem k a)).hom =
      (Module.finrank k (B ⟶ (U).obj) : k) := by
  simp only [traceMap,map_sum]
  rw [Finset.sum_eq_single (1 : T.H),T.difference_one,homTrace_id]
  · intro h _ ne
    erw [homTrace_biproduct k B (orbit G A)]
    apply Finset.sum_eq_zero
    intro g _
    have off : g ≠ h.val*g := by
      intro e
      exact ne (Subtype.ext (mul_right_cancel (e.symm.trans (one_mul g).symm)))
    rw [T.difference_off k a h g g off,map_zero]
  · simp

/-- The underlying multiplicities of the compatible part are those of
ordinary induction divided by the order of H. -/
theorem finrank_carrier_image [CharZero k] {Y : D} (y : T.objects Y)
    (p : U ⟶ Y) (i : Y ⟶ U) [Mono i]
    (e : p ≫ i = T.traceMap (X := U) (T.induced_mem k a)) (B : C) :
    Fintype.card T.H * Module.finrank k (B ⟶ Y.obj) =
      Module.finrank k (B ⟶ (U).obj) := by
  have ip : i ≫ p = (Fintype.card T.H : k) • 𝟙 Y := by
    apply (cancel_mono i).mp
    rw [Category.assoc,e,T.comp_traceMap k _ y,Linear.smul_comp,Category.id_comp]
  have h := T.trace_induced k a B
  rw [← e,comp_hom,homTrace_cyclic,← comp_hom,ip,smul_hom,id_hom,map_smul,smul_eq_mul,
    homTrace_id] at h
  exact_mod_cast h

end Triple
end CatLib.EquivariantObject
