/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:02:04 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleSpectrum
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Ribbon recognition from the tadpole graph, dimensions and twists -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [BraidedFusionCategory k C]
open FusionCenter
variable {D : Type*} [Category.{0} D] [BraidedFusionCategory k D] [CharZero k]
    (A : Alcove k r C) (R : RibbonStructure C) (B : Alcove k r D) (S : RibbonStructure D)
set_option backward.isDefEq.respectTransparency false

namespace Alcove

omit [CharZero k] in
theorem spectral_line (i : J) (f : (A.label i).rep ⟶ A.gen ⊗ A.gen) :
    f ≫ (β_ A.gen A.gen).hom = (A.eigen R i / twistScalar k R A.top) • f := by
  have a := DFunLike.congr_fun (A.scalar R i) f
  change f ≫ (twistScalar k R A.top • (β_ A.gen A.gen).hom) = A.eigen R i • f at a
  rw [Linear.comp_smul] at a
  rw [div_eq_inv_mul,← smul_smul,← a,inv_smul_smul₀ (twist_nonzero R _)]

variable (h : 0 < r)
    (d : ∀ i, ribbonSimpleDimensionOver k R (A.label i) = ribbonSimpleDimensionOver k S (B.label i))
    (t : ∀ i, twistScalar k R (A.label i) = twistScalar k S (B.label i))
    (F : C ⥤ D) [F.Full] [F.Additive] [F.Linear k]
    (e : ∀ i, (B.label i).rep ≅ F.obj (A.label i).rep)

include h d t e in
omit [F.Additive] in
theorem compare_square (u : B.gen ⊗ B.gen ≅ F.obj (A.gen ⊗ A.gen)) :
    u.hom ≫ F.map (β_ A.gen A.gen).hom = (β_ B.gen B.gen).hom ≫ u.hom := by
  apply Semisimple.map_ext_simple (𝟭 D) (IsMultifusionCategory.semisimple (k := k) (B.gen ⊗ B.gen))
  intro j f
  obtain ⟨i,rfl⟩ := B.label.surjective j
  let a := F.preimage ((e i).inv ≫ f ≫ u.hom)
  have w : f ≫ u.hom = (e i).hom ≫ F.map a := by
    rw [show F.map a = _ from F.map_preimage _,Iso.hom_inv_id_assoc]
  change f ≫ u.hom ≫ _ = f ≫ (β_ B.gen B.gen).hom ≫ u.hom
  rw [← assoc,← assoc f (β_ _ _).hom,B.spectral_line S i,Linear.smul_comp,
    w,assoc,← F.map_comp,A.spectral_line R i,F.map_smul,Linear.comp_smul,
    A.eigen_eq R B S h d t,top,t]

omit [F.Full] in
theorem square_full [ExactPairing A.gen A.gen] {Y : D} [ExactPairing Y Y]
    {P : TensorLink F A.gen Y} (p : P.Dual) : (P.mul P).FullPair (P.mul P) := by
  let u := whiskerRightIso (λ_ A.gen) A.gen
  have b : (P.power 2).Pairs (P.mul P) u.hom (whiskerRightIso (λ_ Y) Y).hom :=
    (left_pair P).right P
  intro f
  obtain ⟨g,q⟩ := p.full A.graph.oneNew 2 (u.hom ≫ f ≫ u.inv)
  have z := b.inv.comp (q.comp b)
  rw [assoc,assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id] at z
  exact ⟨_,z⟩

include h d t e in
theorem braided : Nonempty F.Braided := by
  let := exactPairingCongrRight (X := A.gen) A.dual
  let := exactPairingCongrRight (X := B.gen) B.dual
  obtain ⟨U⟩ := edges A.graph
  obtain ⟨V⟩ := edges B.graph
  obtain ⟨s,w⟩ := match_of_dim U V R S (closure R A.dual) (closure S B.dual) d
  obtain ⟨P,l⟩ := U.link V F e s
  have p := U.dual V F e s l w
  let a := eqToIso (congrArg SimpleClass.rep A.zero) ≪≫ fusionUnitClassRepIso k
  let b := eqToIso (congrArg SimpleClass.rep B.zero) ≪≫ fusionUnitClassRepIso k
  let v := b.symm ≪≫ e 0 ≪≫ F.mapIso a
  obtain ⟨g,q⟩ := A.square_full F p (β_ A.gen A.gen).hom
  have z : g = (β_ B.gen B.gen).hom := (cancel_mono ((P.mul P).value v).hom).mp
    ((q.value_natural v).trans (A.compare_square R B S h d t F e _))
  rw [z] at q
  exact TensorLink.recognition v p q A.graph.oneNew r A.graph.covers


include e t in
omit [F.Full] [CharZero k] in
theorem twists (Z : C) : F.map (R.θ.hom.app Z) = S.θ.hom.app (F.obj Z) := by
  have a (i : J) : F.map (R.θ.hom.app (A.label i).rep) =
      S.θ.hom.app (F.obj (A.label i).rep) := by
    apply (cancel_epi (e i).hom).mp
    have n := S.θ.hom.naturality (e i).hom
    change (e i).hom ≫ S.θ.hom.app _ = S.θ.hom.app _ ≫ (e i).hom at n
    erw [n,← twistScalar_smul_id k R (A.label i),← twistScalar_smul_id k S (B.label i),t,F.map_smul,F.map_id,
      Linear.smul_comp,Linear.comp_smul,id_comp,comp_id]
  apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) Z)
  intro j f
  obtain ⟨i,rfl⟩ := A.label.surjective j
  have m := R.θ.hom.naturality f
  change f ≫ R.θ.hom.app _ = R.θ.hom.app _ ≫ f at m
  erw [← F.map_comp,m,F.map_comp,a i]
  exact (S.θ.hom.naturality (F.map f)).symm

include h d t in
/-- Isomorphic labelled tadpole graphs, with the same simple dimensions and
twists, determine a linear braided equivalence preserving the ribbon structure. -/
theorem ribbon :
    ∃ E : LinearBraidedEquivalence k C D,
      (∀ i, Nonempty ((B.label i).rep ≅ E.equiv.functor.obj (A.label i).rep)) ∧
      ∀ Z, E.equiv.functor.map (R.θ.hom.app Z) = S.θ.hom.app (E.equiv.functor.obj Z) := by
  let v : ChannelComparison.Labels (fun i => (A.label i).rep) := ⟨A.label,fun _ => Iso.refl _⟩
  let w : ChannelComparison.Labels (fun i => (B.label i).rep) := ⟨B.label,fun _ => Iso.refl _⟩
  obtain ⟨E,lin,⟨g⟩⟩ := v.equivalence (k := k) w
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  let : E.functor.Linear k := lin
  obtain ⟨b⟩ := A.braided R B S h d t E.functor g
  exact ⟨{ equiv := E, braided := b, additive := inferInstance, linear := lin },fun i => ⟨g i⟩,A.twists R B S t E.functor g⟩

end Alcove

end CatLib.SlTwo.Tadpole
