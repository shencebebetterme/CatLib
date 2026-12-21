/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:57:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.SplitProduct

/-! # Balanced products with a global section -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {T : BalancedBifunctor C M N P} {L : ObjectProperty M} {Q : ObjectProperty P}
namespace Splitting
variable (s : Splitting T ⊤ ⊤)

def sectionFunctor : P ⥤ N := (⊤ : ObjectProperty P).lift (𝟭 P) (fun _ => trivial) ⋙ s.R

def descend {F G : P ⥤ D} (u : T.postcompose F ⟶ T.postcompose G) : F ⟶ G :=
  Functor.whiskerLeft ((⊤ : ObjectProperty P).lift (𝟭 P) (fun _ => trivial)) (s.lift u)

include s in
theorem descend_eq {F G : P ⥤ D} (u : T.postcompose F ⟶ T.postcompose G) (m : M) (n : N) :
    (s.descend u).app (T.toFunctor.obj (m,n)) = u.hom.app (m,n) :=
  s.lift_eq (m := m) trivial u n

def descentIso (B : BalancedBifunctor C M N D) :
    B ≅ T.postcompose (s.sectionFunctor ⋙ B.second s.U) := by
  let e : s.R ⋙ B.second s.U ≅ (⊤ : ObjectProperty P).ι ⋙ s.sectionFunctor ⋙ B.second s.U :=
    Iso.refl _
  exact isoMk (NatIso.ofComponents (fun p => s.compare (m := p.1) trivial B e p.2)
    (fun {p q} f => s.compare_natural (m := p.1) (p := q.1) trivial trivial B e f.1 f.2))
    (fun m => s.compare_balance (m := m) trivial B e)

section
variable [Preadditive M] [Preadditive N] [Preadditive P] [Preadditive D]
    (k : Type*) [Field k] [Linear k M] [Linear k N] [Linear k P] [Linear k D]
    [s.sectionFunctor.Additive] [s.sectionFunctor.Linear k]

include s in
theorem linear_universal (t : bilinearBalanced k T) :
    (balancedRestriction D T t).IsEquivalence where
  faithful := ⟨by
    intro F G u v h
    apply ObjectProperty.hom_ext
    ext x
    exact s.detect (fun m n => NatTrans.congr_app (congrArg (fun z => z.hom.hom) h) (m,n))
      (x := x) trivial⟩
  full := ⟨fun u => ⟨ObjectProperty.homMk (s.descend u.hom),
    ObjectProperty.hom_ext _ (Hom.ext (NatTrans.ext (funext fun p => s.descend_eq u.hom p.1 p.2)))⟩⟩
  essSurj := ⟨fun B => by
    obtain ⟨h,t⟩ := B.property.2 s.U
    exact ⟨⟨s.sectionFunctor ⋙ B.obj.second s.U,inferInstance,inferInstance⟩,
      ⟨ObjectProperty.isoMk _ (s.descentIso B.obj).symm⟩⟩⟩

end

variable [Abelian M] [Abelian N] [Abelian P] [Abelian D]
    (k : Type*) [Field k] [Linear k M] [Linear k N] [Linear k P] [Linear k D]
    (h : rightExactLinear k P N s.sectionFunctor)
    (t : rightExactBalanced C M N P k T)

include h in
theorem rex_universal :
    (relativeDeligneRestriction D k ⟨T,t⟩).IsEquivalence where
  faithful := ⟨by
    intro F G u v w
    apply ObjectProperty.hom_ext
    ext x
    exact s.detect (fun m n => NatTrans.congr_app (congrArg (fun z => z.hom.hom) w) (m,n))
      (x := x) trivial⟩
  full := ⟨fun u => ⟨ObjectProperty.homMk (s.descend u.hom),
    ObjectProperty.hom_ext _ (Hom.ext (NatTrans.ext (funext fun p => s.descend_eq u.hom p.1 p.2)))⟩⟩
  essSurj := ⟨fun B =>
    ⟨⟨s.sectionFunctor ⋙ B.obj.second s.U,rightExactLinear_comp k D h (B.property.2 s.U)⟩,
      ⟨ObjectProperty.isoMk _ (s.descentIso B.obj).symm⟩⟩⟩

def product : RelativeDeligneTensorProduct (C := C) (M := M) (N := N) (P := P) k where
  tensor := ⟨T,t⟩
  universal _ _ _ _ := s.rex_universal k h t

end Splitting
end CatLib.BalancedBifunctor
