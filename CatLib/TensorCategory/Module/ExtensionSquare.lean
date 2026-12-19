/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:17:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.SliceSquare

/-! # The second dual arrow for equivalent marked extensions -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open IdentityLineator RestrictAction RightExactModuleFunctor
variable {k : Type l} [Field k] {A B D E M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} D] [Category* E]
    [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    [RightRigidCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction E N]
    (F : B ⥤ E) (G : D ⥤ E) (H : B ⥤ D) [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (z : H ⋙ G ≅ F) [z.hom.IsMonoidal]
    (i : A ⥤ B) (j : A ⥤ D) [i.Monoidal] [j.Monoidal]
    (p : i ⋙ H ≅ j)
    (J : M ⥤ N)
    (x : letI := action F N; letI := action i N; J.LeftLinear A)
    (y : letI := action G N; letI := action j N; J.LeftLinear A)
set_option quotPrecheck false
local notation "T" => triangleDual F G H z N k
local notation "a₀" => (letI := action F N; letI := action i N; letI := x; μₗ (C := A) J)
local notation "b₀" => (letI := action G N; letI := action j N; letI := y; μₗ (C := A) J)


variable (r : rightExactLinear k M N J)

def marked :
    letI := action F N
    letI := action i N
    RightExactModuleFunctor A M N k := by
  letI := action F N
  letI := action i N
  exact ⟨{ toFunctor := J, linear := x }, r⟩

local notation "I" => marked F i J x r
local notation "K" => marked G j J y r

/-- The lifts of module endofunctors agree monoidally across a
comparison of marked extensions. -/
theorem square
    (h : ∀ a m, z.hom.app (i.obj a) ⊵ₗ J.obj m ≫ a₀ a m =
      G.map (p.hom.app a) ⊵ₗ J.obj m ≫ b₀ a m)
    (s : letI := action F N; (orbit i (I)).IsEquivalence)
    (s' : letI := action G N; (orbit j (K)).IsEquivalence) :
    letI := action G N
    letI := action F N
    letI := s
    letI := s'
    ∃ e : lift j (K) ⋙ (T) ≅ lift i (I), e.hom.IsMonoidal := by
  let := action G N
  let := action F N
  let U := lift j (K)
  let V := U ⋙ (T)
  let t (X : DualModuleCategory A M k) :
      J ⋙ (V.obj X).unmop.obj.toFunctor ≅ X.unmop.obj.toFunctor ⋙ J :=
    NatIso.ofComponents (atSlice j (K) X) (by intro m n g; exact natural_obj j (K) X g)
  suffices ∃ e : V ≅ lift i (I), e.hom.IsMonoidal ∧
      ∀ X m, (e.hom.app X).unmop.hom.hom.app (J.obj m) ≫
        (atSlice i (I) X m).hom = (t X).hom.app m by
    obtain ⟨e,he,_⟩ := this
    exact ⟨e,he⟩
  refine unique i (I) V t ?_ ?_ ?_ ?_
  · intro X
    let := action j N
    exact transport_square F G H z i j p J x y h (U.obj X) X (t X).hom
      (((comparison j (K)).hom.app X).hom.comm)
  · intro X Y f m
    exact natural j (K) f m
  · intro m
    change ((𝟙 _ ≫ 𝟙 _) ≫ (unit j (K)).hom.unmop.hom.hom.app (J.obj m)) ≫
      (atSlice j (K) _ m).hom = 𝟙 _
    rw [Category.id_comp,Category.id_comp]
    exact unit_app j (K) m
  · intro X Y m
    change ((𝟙 _ ≫ 𝟙 _) ≫ (mul j (K) X Y).hom.unmop.hom.hom.app (J.obj m)) ≫
      (atSlice j (K) _ m).hom = _
    rw [Category.id_comp,Category.id_comp]
    exact mul_app j (K) X Y m

end CatLib.ExtensionLift
