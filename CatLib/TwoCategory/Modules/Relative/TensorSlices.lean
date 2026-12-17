/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:58:19 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Tensor

/-! # Units and compositors for one-variable relative tensoring -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
universe u v

section Models
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (H : M' ⟶ M'') (K : N' ⟶ N'')

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

/-- A 2-cell of bimodule functors out of a relative tensor product is
determined on exterior objects. -/
theorem pure_ext {J L : P ⟶ P'} {s t : J ⟶ L}
    (h : ∀ m n, s.hom.hom.app (x m n) = t.hom.hom.app (x m n)) : s = t :=
  hom_ext (T.toRelativeDeligneTensorProduct.ext_of_rightExact J.property L.property h)

theorem tensorId_hom_app (m : M.carrier) (n : N.carrier) :
    (tensorId T).hom.hom.hom.app (x m n) = ((tensorMapSquare T T (𝟙 M) (𝟙 N)).app m n).hom :=
  T.toRelativeDeligneTensorProduct.mapIdentity_app m n

@[reassoc] theorem tensorComp_hom_app (m : M.carrier) (n : N.carrier) :
    (tensorComp T S U F G H K).hom.hom.hom.app (x m n) ≫
      ((tensorMapSquare T U (F ≫ H) (G ≫ K)).app m n).hom =
    (tensorMap S U H K).obj.toFunctor.map ((tensorMapSquare T S F G).app m n).hom ≫
      ((tensorMapSquare S U H K).app (F.obj.toFunctor.obj m) (G.obj.toFunctor.obj n)).hom :=
  T.toRelativeDeligneTensorProduct.mapComposite_app S.toRelativeDeligneTensorProduct
    U.toRelativeDeligneTensorProduct ((forgetRight M M').obj F) ((forgetLeft N N').obj G)
    ((forgetRight M' M'').obj H) ((forgetLeft N' N'').obj K) m n

end Models

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

section Left
variable (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    {N N' N'' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    (F : N ⟶ N') (G : N' ⟶ N'')
local notation "T" => M.relativeTensor N
local notation "S" => M.relativeTensor N'
local notation "U" => M.relativeTensor N''
local notation "J" => M.relativeTensorLeft E

theorem relativeTensorLeft_mapId_hom_app (m : M.carrier) (n : N.carrier) :
    ((J).mapId N).hom.hom.hom.app ((T).tensor.obj.toFunctor.obj (m,n)) =
      ((tensorMapSquare (T) (T) (𝟙 M) (𝟙 N)).app m n).hom := by
  have e : ((J).mapId N).hom = (tensorId (T)).hom := by
    change (tensorHom (T) (T)).map (𝟙 (𝟙 M,𝟙 N)) ≫ _ = _
    rw [(tensorHom (T) (T)).map_id, Category.id_comp]
    rfl
  rw [e, tensorId_hom_app]

@[reassoc] theorem relativeTensorLeft_mapComp_inv_app (m : M.carrier) (n : N.carrier) :
    ((J).mapComp F G).inv.hom.hom.app ((T).tensor.obj.toFunctor.obj (m,n)) ≫
      ((tensorMapSquare (T) (U) (𝟙 M) (F ≫ G)).app m n).hom =
    ((J).map G).obj.toFunctor.map ((tensorMapSquare (T) (S) (𝟙 M) F).app m n).hom ≫
      ((tensorMapSquare (S) (U) (𝟙 M) G).app m (F.obj.toFunctor.obj n)).hom := by
  have h := tensorMap₂_app (T) (U) (ρ_ (𝟙 M)).hom (𝟙 (F ≫ G)) m n
  change _ = _ ≫ (U).tensor.obj.toFunctor.map
    (𝟙 ((𝟙 M ≫ 𝟙 M).obj.toFunctor.obj m,(F ≫ G).obj.toFunctor.obj n)) at h
  rw [(U).tensor.obj.toFunctor.map_id,
    Category.comp_id ((tensorMapSquare (T) (U) (𝟙 M ≫ 𝟙 M) (F ≫ G)).app m n).hom] at h
  change ((tensorComp (T) (S) (U) (𝟙 M) F (𝟙 M) G).hom.hom.hom.app _ ≫
    (tensorMap₂ (T) (U) (ρ_ (𝟙 M)).hom (𝟙 (F ≫ G))).hom.hom.app _) ≫ _ = _
  rw [Category.assoc, h, tensorComp_hom_app]
  rfl

end Left

section Right
variable (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    {M M' M'' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    (F : M ⟶ M') (G : M' ⟶ M'')
local notation "T" => M.relativeTensor N
local notation "S" => M'.relativeTensor N
local notation "U" => M''.relativeTensor N
local notation "J" => N.relativeTensorRight C

theorem relativeTensorRight_mapId_hom_app (m : M.carrier) (n : N.carrier) :
    ((J).mapId M).hom.hom.hom.app ((T).tensor.obj.toFunctor.obj (m,n)) =
      ((tensorMapSquare (T) (T) (𝟙 M) (𝟙 N)).app m n).hom := by
  have e : ((J).mapId M).hom = (tensorId (T)).hom := by
    change (tensorHom (T) (T)).map (𝟙 (𝟙 M,𝟙 N)) ≫ _ = _
    rw [(tensorHom (T) (T)).map_id, Category.id_comp]
    rfl
  rw [e, tensorId_hom_app]

@[reassoc] theorem relativeTensorRight_mapComp_inv_app (m : M.carrier) (n : N.carrier) :
    ((J).mapComp F G).inv.hom.hom.app ((T).tensor.obj.toFunctor.obj (m,n)) ≫
      ((tensorMapSquare (T) (U) (F ≫ G) (𝟙 N)).app m n).hom =
    ((J).map G).obj.toFunctor.map ((tensorMapSquare (T) (S) F (𝟙 N)).app m n).hom ≫
      ((tensorMapSquare (S) (U) G (𝟙 N)).app (F.obj.toFunctor.obj m) n).hom := by
  have h := tensorMap₂_app (T) (U) (𝟙 (F ≫ G)) (λ_ (𝟙 N)).hom m n
  change _ = _ ≫ (U).tensor.obj.toFunctor.map
    (𝟙 ((F ≫ G).obj.toFunctor.obj m,(𝟙 N ≫ 𝟙 N).obj.toFunctor.obj n)) at h
  rw [(U).tensor.obj.toFunctor.map_id,
    Category.comp_id ((tensorMapSquare (T) (U) (F ≫ G) (𝟙 N ≫ 𝟙 N)).app m n).hom] at h
  change ((tensorComp (T) (S) (U) F (𝟙 N) G (𝟙 N)).hom.hom.hom.app _ ≫
    (tensorMap₂ (T) (U) (𝟙 (F ≫ G)) (λ_ (𝟙 N)).hom).hom.hom.app _) ≫ _ = _
  rw [Category.assoc, h, tensorComp_hom_app]
  rfl

end Right

end CatLib.FiniteSemisimpleBimoduleCategory
