/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:55:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.MarkedDual
public import CatLib.TensorCategory.Module.MoritaHomCenter
public import CatLib.TensorCategory.Module.DualCenterConjugation
public import CatLib.TensorCategory.Center.SimpleModuleCenter

/-! # Descent of a prescribed central action

Pass a module over the reversed dual back through the Morita equivalence
of module categories. The comparison on centers is computed on mixed
module functors by their lineators.

See EGNO, *Tensor Categories*, §§7.12–7.16, and
Kong–Zheng, *The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib.RealizesCenterAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory FusionCenter MonoidallyIsomorphic
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
universe v

private theorem descend_iso {A B D X : Type*} [Category* A] [Category* B]
    [Category* D] [Category* X] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory D] [MonoidalCategory X]
    (G : A ⥤ Center D) [G.Monoidal] (P : A ⥤ Center X) [P.Monoidal]
    (K : D ⥤ B) [K.Monoidal] [K.IsEquivalence] (S : X ⥤ B) [S.Monoidal] [S.IsEquivalence]
    (w : MonoidallyIsomorphic (G ⋙ mapEquivalence K) (P ⋙ mapEquivalence S)) :
    letI : K.asEquivalence.functor.Monoidal := inferInstanceAs K.Monoidal
    letI := K.asEquivalence.inverseMonoidal
    MonoidallyIsomorphic G (P ⋙ mapEquivalence (S ⋙ K.asEquivalence.inverse)) := by
  let : K.asEquivalence.functor.Monoidal := inferInstanceAs K.Monoidal
  let := K.asEquivalence.inverseMonoidal
  let L := S ⋙ K.asEquivalence.inverse
  have a : MonoidallyIsomorphic (L ⋙ K) S :=
    (assoc _ _ _).trans (((counit K.asEquivalence).whiskerLeft _).trans (MonoidallyIsomorphic.rightUnitor S))
  obtain ⟨e, h⟩ := a
  have b : MonoidallyIsomorphic (mapEquivalence L ⋙ mapEquivalence K) (mapEquivalence S) :=
    MonoidallyIsomorphic.trans ⟨mapEquivalenceComp _ _, inferInstance⟩
      ⟨mapEquivalenceIso e, inferInstance⟩
  exact cancel (mapEquivalence K) <| w.trans <| (b.symm.whiskerLeft _).trans (assoc _ _ _).symm

variable {k : Type*} [Field k] {C X : Type v} [Category.{v} C] [Category.{v} X]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k X]
    {M : Type v} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M)
    (P : Center C ⥤ Center X) [P.Monoidal]
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
set_option quotPrecheck false
local notation "A" => (CentralEnd.moduleCenterEquivalence k hf).equiv.functor
local instance markedRex {Y : Type*} [Category* Y] [MonoidalCategory Y] [RigidCategory Y]
    {Z : Type*} [Category* Z] [MonoidalLeftAction Y Z] (c : Y) :
    PreservesFiniteColimits (actionLeft Z c) := (actionLeft_exact c).2

/-- A realization over the reversed dual of a faithful exact module gives
one over the original finite multitensor category. -/
theorem descend (Q : Center (D) ⥤ Center X) [Q.Monoidal]
    (q : MonoidallyIsomorphic ((A) ⋙ Q) P)
    (r : letI := reverseFiniteMultitensorOfExact k ex; RealizesCenterAction k Q) :
    RealizesCenterAction k P := by
  let d := reverseFiniteMultitensorOfExact k ex
  let := d.rigid
  obtain ⟨B, _, _, _, _, linB, _, exB, ⟨b,nz⟩, F, _, _, _, _, i⟩ := r
  obtain ⟨N, _, _, _, _, finN, linN, exN, ⟨T⟩⟩ := moritaEssentiallySurjective k ex hf B linB exB
  let R := RightExactModuleFunctor C M N k
  let := RightExactModuleFunctor.abelian k C M N
  let := precompositionLinearModuleCategory k ex exN
  let := RightExactModuleFunctor.finiteAbelian k C M N
  have nN : ∃ n : N, ¬ IsZero n := by
    by_contra! h
    apply nz
    rw [IsZero.iff_id_eq_zero]
    let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    apply T.toFunctor.map_injective
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (h _).eq_of_src _ _
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let U := (T.dualEquivalence k).functor
  let := moritaHom_isEquivalence k M ex exN exN hf
  let K := reversedFunctor (moritaHom k M exN exN)
  let : K.IsEquivalence :=
    inferInstanceAs (reversedEquivalence (moritaHom k M exN exN).asEquivalence).functor.IsEquivalence
  let := finiteMultitensorOfExact k exN
  let := finiteMultitensorOfExact k (precompositionExact k ex exN)
  let := finiteMultitensorOfExact k exB
  let : K.Additive := Functor.additive_of_preserves_binary_products _
  let : K.Linear k := ⟨fun f r => congrArg Quiver.Hom.mop
    ((moritaHom k M exN exN).map_smul r f.unmop)⟩
  let : U.Additive := Functor.additive_of_preserves_binary_products _
  let hK : K.Monoidal := by unfold K; infer_instance
  let : K.asEquivalence.functor.Monoidal := hK
  let := K.asEquivalence.inverseMonoidal
  let : K.asEquivalence.functor.Additive := inferInstanceAs K.Additive
  let : K.asEquivalence.functor.Linear k := inferInstanceAs (K.Linear k)
  let := K.asEquivalence.inverse_additive
  let := K.asEquivalence.inverseLinear k
  let S := F ⋙ U
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, linN, finN, exN, nN,
    S ⋙ K.asEquivalence.inverse, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine descend_iso (centerAction C N k) P K S ?_
  have u : MonoidallyIsomorphic (mapEquivalence F ⋙ mapEquivalence U) (mapEquivalence S) :=
    ⟨mapEquivalenceComp F U, inferInstance⟩
  have v : MonoidallyIsomorphic (centerAction (D) R k) (Q ⋙ mapEquivalence S) :=
    (ModuleFunctor.conjugate_centerAction T k).trans <|
      (i.whiskerRight (mapEquivalence U)).trans <| (assoc _ _ _).trans (u.whiskerLeft Q)
  have a : MonoidallyIsomorphic ((A) ⋙ centerAction (D) R k)
      (centerAction C N k ⋙ mapEquivalence K) := moritaHom_center k M exN
  exact a.symm.trans <|
    (v.whiskerLeft (A)).trans <| (assoc _ _ _).symm.trans (q.whiskerRight _)

end CatLib.RealizesCenterAction
