/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:22:59 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Equivalence
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Classification
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Tannakian reconstruction for symmetric fusion categories

Over an algebraically closed field of characteristic zero a braided fiber
functor on a symmetric fusion category exhibits that category as
`FDRep k G`, with `G ≃* Aut⊗(F)`. The comparison uses the given vector
spaces, maps and tensorators. Conversely the ordinary forgetful functor
on representations supplies a braided fiber functor.

See Deligne–Milne, *Tannakian Categories*, §2, and
Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §§5.2–5.3 and 9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w u v
namespace Tannaka
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [FiniteAbelianCategory k C]

/-- The tensor automorphism group of a fiber functor is finite,
without restrictions on the characteristic. -/
theorem finite_tensorAut {F : C ⥤ ModuleCat.{w} k} [F.Monoidal] (h : IsFiberFunctor k F) :
    Finite (TensorAut F) := by
  obtain ⟨r⟩ := Representative.exists_of_fiber F h
  let := h.finite
  exact r.finite

/-- A copy of the finite tensor automorphism group in the universe
of the scalar field, so `FDRep k G` is available without size restrictions. -/
theorem exists_group {F : C ⥤ ModuleCat.{w} k} [F.Monoidal] (h : IsFiberFunctor k F) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧ Nonempty (G ≃* TensorAut F) := by
  let := finite_tensorAut h
  let e : Shrink.{w} (TensorAut F) ≃* TensorAut F := Shrink.mulEquiv
  exact ⟨_, inferInstance, Finite.of_injective e e.injective, ⟨e⟩⟩

variable [IsAlgClosed k] [CharZero k] [RightRigidCategory C]
  [BraidedCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Braided]
  {G : Type w} [Group G]

/-- Tannakian reconstruction with a specified group identification.
The representation attached to `X` is `F(X)` acted on by `g ↦ e(g)_X`. -/
def braidedEquivalence (h : IsFiberFunctor k F) (e : G ≃* TensorAut F)
    (ss : ∀ X : C, IsFiniteSemisimple X) : LinearBraidedEquivalence k C (FDRep k G) := by
  let r := Classical.choice (Representative.exists_of_fiber F h)
  let := r.comparison_isEquivalence e h (liftsFlip_of_braided F) ss
  let := h.linear
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  exact { equiv := (comparison e.toMonoidHom h.finite).asEquivalence
          braided := inferInstanceAs (comparison e.toMonoidHom h.finite).Braided
          additive := inferInstanceAs (comparison e.toMonoidHom h.finite).Additive
          linear := inferInstanceAs ((comparison e.toMonoidHom h.finite).Linear k) }

/-- Forgetting the reconstructed representation recovers the original
fiber functor on objects and maps by definitional equality. -/
theorem braidedEquivalence_forget (h : IsFiberFunctor k F) (e : G ≃* TensorAut F)
    (ss : ∀ X : C, IsFiniteSemisimple X) :
    (braidedEquivalence h e ss).equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙
      (ModuleCat.isFG k).ι = F := rfl

/-- A braided fiber functor yields a finite group and a braided linear
equivalence whose composite with the forgetful functor is `F`. -/
theorem reconstruct (h : IsFiberFunctor k F) (ss : ∀ X : C, IsFiniteSemisimple X) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧ Nonempty (G ≃* TensorAut F) ∧
      ∃ E : LinearBraidedEquivalence k C (FDRep k G),
        E.equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι = F := by
  obtain ⟨H,i,fin,⟨e⟩⟩ := exists_group h
  exact ⟨H,i,fin,⟨e⟩,braidedEquivalence h e ss,braidedEquivalence_forget h e ss⟩

end Tannaka

/-- For a symmetric fusion category over an algebraically closed field
of characteristic zero, having a braided fiber functor is equivalent to
being linearly braided equivalent to `Repₖ(G)` for some finite group `G`. -/
theorem isTannakian_iff_exists_fdRep (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [SymmetricCategory C] :
    IsTannakian k C ↔ ∃ (G : Type w) (_ : Group G), Finite G ∧
      Nonempty (LinearBraidedEquivalence k C (FDRep k G)) := by
  have ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  constructor
  · rintro ⟨F,b,h⟩
    obtain ⟨G,i,fin,_,E,_⟩ := Tannaka.reconstruct (F := F) h ss
    exact ⟨G,i,fin,⟨E⟩⟩
  · rintro ⟨G,i,_,⟨E⟩⟩
    let F := E.equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι
    let (X : C) : Projective X := projective_of_semisimple ss X
    have ex := exact_of_all_projective F
    exact ⟨F,inferInstance,inferInstance,inferInstance,ex.1,ex.2,
      fun X => inferInstanceAs (FiniteDimensional k (E.equiv.functor.obj X))⟩

end CatLib
