module

public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal
public import CatLib.CategoryTheory.Abelian.TensorCoefficient
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Algebra.Opposite

/-! # Eilenberg–Watts for unrestricted modules (EGNO 2.5.5)

An arbitrary sum is the filtered colimit of its finite subsums. Consequently
a right exact functor commuting with filtered colimits has the canonical
tensor presentation at the regular module. In the other direction, take the
left adjoint to the module-valued Hom of a bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u

section Colimits
open CoproductsFromFiniteFiltered
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [HasColimits C]
    (F : C ⥤ D) [PreservesFiniteColimits F] [PreservesFilteredColimits F]

/-- A map out of the image of a direct sum is determined on the finite subsums. -/
theorem preservesSum {J : Type u} (f : J → C) : PreservesColimit (Discrete.functor f) F := by
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
  refine (isColimitMapCoconeCofanMkEquiv F f (Sigma.ι f)).symm ?_
  let X (s : Finset (Discrete J)) (x : s) := f x.val.as
  let c := finiteSubcoproductsCocone f
  let hc := isColimitOfPreserves F (isColimitFiniteSubproductsCocone f)
  let h (s : Finset (Discrete J)) := isColimitOfHasCoproductOfPreservesColimit F (X s)
  have inc (s : Finset (Discrete J)) (x : s) :
      F.map (Sigma.ι (X s) x) ≫ F.map (c.ι.app s) = F.map (Sigma.ι f x.val.as) := by
    rw [← F.map_comp]
    simp [X, c]
  let legs (t : Cofan fun j => F.obj (f j)) (s : Finset (Discrete J)) :
      Cofan (fun x : s => F.obj (X s x)) := Cofan.mk t.pt (fun x : s => t.inj x.val.as)
  have fac (t : Cofan fun j => F.obj (f j)) (s : Finset (Discrete J)) (x : s) :
      F.map (Sigma.ι (X s) x) ≫ (h s).desc (legs t s) = t.inj x.val.as :=
    (h s).fac (legs t s) ⟨x⟩
  let lift (t : Cofan fun j => F.obj (f j)) :
      Cocone (liftToFinsetObj (Discrete.functor f) ⋙ F) :=
    { pt := t.pt
      ι := {
        app := fun s => (h s).desc (legs t s)
        naturality := by
          intro s r i
          apply (h s).hom_ext
          rintro ⟨x⟩
          change F.map (Sigma.ι (X s) x) ≫ F.map _ ≫ _ = F.map (Sigma.ι (X s) x) ≫ _ ≫ 𝟙 _
          rw [← Category.assoc, ← F.map_comp, Category.comp_id]
          rw [fac]
          have eq := fac t r ⟨x.val, i.down.down x.property⟩
          simpa [X] using eq } }
  refine Cofan.IsColimit.mk _ (fun t => hc.desc (lift t)) ?_ ?_
  · intro t j
    let s := ({Discrete.mk j} : Finset (Discrete J))
    let x : s := ⟨Discrete.mk j, by simp [s]⟩
    change F.map (Sigma.ι f j) ≫ _ = _
    rw [← show _ = F.map (Sigma.ι f j) from inc s x, Category.assoc]
    exact (congrArg (F.map (Sigma.ι (X s) x) ≫ ·) (hc.fac (lift t) s)).trans
      (fac t s x)
  · intro t m hm
    apply hc.hom_ext
    intro s
    rw [hc.fac]
    apply (h s).hom_ext
    rintro ⟨x⟩
    rw [← Category.assoc]
    exact ((congrArg (· ≫ m) (inc s x)).trans (hm x.val.as)).trans (fac t s x).symm

/-- Commuting with finite and filtered colimits suffices for cocontinuity. -/
theorem preservesColimits : PreservesColimits F := by
  have h (J : Type u) : PreservesColimitsOfShape (Discrete J) F := by
    have := fun (f : J → C) => preservesSum F f
    exact preservesColimitsOfShape_of_discrete _
  exact preservesColimits_of_preservesCoequalizers_and_coproducts F

end Colimits

/-- A k-central A-bimodule, with arbitrary underlying left module. -/
structure CentralBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying left module. -/
  V : ModuleCat.{u} A
  /-- Right multiplication by elements of A, acting by left module maps. -/
  action : Aᵐᵒᵖ →ₐ[k] End V

namespace CentralBimodule
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- A morphism of bimodules is a left module map commuting with the right actions. -/
structure Hom (M N : CentralBimodule k A) where
  hom : M.V ⟶ N.V
  comm (a : Aᵐᵒᵖ) : (M.action a).asHom ≫ hom = hom ≫ (N.action a).asHom

attribute [reassoc] Hom.comm

variable {M N P : CentralBimodule k A}

theorem Hom.ext {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (CentralBimodule k A) where
  Hom := Hom
  id M := ⟨𝟙 M.V, fun a => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by rw [f.comm_assoc, g.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (M : CentralBimodule k A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V := rfl

@[simp] theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A left module isomorphism commuting with the right actions is a bimodule isomorphism. -/
def isoMk (i : M.V ≅ N.V)
    (h : ∀ a : Aᵐᵒᵖ, (M.action a).asHom ≫ i.hom = i.hom ≫ (N.action a).asHom) :
    M ≅ N where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun a => by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, Category.assoc, h, i.inv_hom_id_assoc, i.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

@[simp] theorem isoMk_hom_hom (i : M.V ≅ N.V) (h) :
    (isoMk (M := M) (N := N) i h).hom.hom = i.hom := rfl

@[simp] theorem isoMk_inv_hom (i : M.V ≅ N.V) (h) :
    (isoMk (M := M) (N := N) i h).inv.hom = i.inv := rfl

/-- Forget the right action. -/
def forget (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    CentralBimodule k A ⥤ ModuleCat.{u} A where
  obj M := M.V
  map f := f.hom

instance : (forget k A).Faithful where
  map_injective h := hom_ext h

/-- The space of left module maps which also commute with the right actions. -/
def homSubmodule (M N : CentralBimodule k A) : Submodule k (M.V ⟶ N.V) where
  carrier := {f | ∀ a, (M.action a).asHom ≫ f = f ≫ (N.action a).asHom}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro f g hf hg a
    rw [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  smul_mem' := by
    intro r f hf a
    rw [Linear.comp_smul, Linear.smul_comp, hf a]

/-- A bimodule map is precisely a vector in the intertwiner subspace. -/
def homEquiv (M N : CentralBimodule k A) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩

instance preadditive : Preadditive (CentralBimodule k A) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance linear : Linear k (CentralBimodule k A) where
  homModule M N :=
    let e : (M ⟶ N) ≃+ homSubmodule M N := { homEquiv M N with map_add' := fun _ _ => rfl }
    e.module k
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

variable {M N : CentralBimodule k A}

@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem smul_hom (r : k) (f : M ⟶ N) : (r • f).hom = r • f.hom := rfl

instance forget_additive : (forget k A).Additive where map_add := rfl

instance forget_linear : (forget k A).Linear k where map_smul _ _ := rfl

end CentralBimodule

/-- The regular left module as generator. -/
abbrev regular (A : Type u) [Ring A] : ModuleCat.{u} A := ModuleCat.of A A

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Evaluation at one in the regular left module. -/
def elementEquiv (X : ModuleCat A) : X ≃+ (regular A ⟶ X) where
  toFun := element
  invFun f := f.hom 1
  left_inv x := one_smul A x
  right_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul A (f.hom 1)))
  map_add' x y := ModuleCat.hom_ext (LinearMap.ext fun a => smul_add a x y)

/-- Every endomorphism of the regular module is right multiplication. -/
def regularEnd (A : Type u) [Ring A] : Aᵐᵒᵖ ≃+* End (regular A) :=
  (RingEquiv.moduleEndSelf A).trans (ModuleCat.endRingEquiv (regular A)).symm

theorem regularEnd_comp (X : ModuleCat A) (x : X) (a : A) :
    (regularEnd A (.op a)).asHom ≫ elementEquiv X x = elementEquiv X (a • x) :=
  ModuleCat.hom_ext (LinearMap.ext fun b => mul_smul b a x)

section Evaluation
variable (k A)
attribute [local instance] compositionMonoidalCategory

/-- The exact hypotheses of EGNO 2.5.5. -/
def continuousRightExact : ObjectProperty (ModuleCat.{u} A ⥤ ModuleCat.{u} A) :=
  fun F => rightExactLinear k _ _ F ∧ PreservesFilteredColimits F

/-- Right exact linear endofunctors commuting with all small filtered colimits. -/
abbrev RightExactEnd := (continuousRightExact k A).FullSubcategory

local instance : (continuousRightExact k A).IsMonoidal where
  prop_unit := ⟨⟨inferInstanceAs (PreservesFiniteColimits (𝟭 (ModuleCat.{u} A))),
    inferInstanceAs ((𝟭 (ModuleCat.{u} A)).Linear k)⟩,
    inferInstanceAs (PreservesFilteredColimits (𝟭 (ModuleCat.{u} A)))⟩
  prop_tensor F G hF hG := by
    have : PreservesFilteredColimits F := hF.2
    have : PreservesFilteredColimits G := hG.2
    exact ⟨rightExactLinear_comp k _ (F := G) (G := F) hG.1 hF.1,
      inferInstanceAs (PreservesFilteredColimits (G ⋙ F))⟩

instance : MonoidalCategory (RightExactEnd k A) :=
  ObjectProperty.fullMonoidalSubcategory (continuousRightExact k A)

theorem rightExactEnd_additive (F : RightExactEnd k A) : F.obj.Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ F.property.1.1

theorem rightExactEnd_preserves (F : RightExactEnd k A) : PreservesColimits F.obj := by
  have : PreservesFiniteColimits F.obj := F.property.1.1
  have : PreservesFilteredColimits F.obj := F.property.2
  exact preservesColimits F.obj

/-- Right multiplication on the regular module induces the commuting
right action on the value of the functor. -/
def evaluationAction (F : RightExactEnd k A) : Aᵐᵒᵖ →ₐ[k] End (F.obj.obj (regular A)) := by
  have : F.obj.Linear k := F.property.1.2
  have := rightExactEnd_additive k A F
  refine {
    toRingHom := (TensorPresentation.mapAction (regular A) F.obj).comp (regularEnd A).toRingHom
    commutes' := ?_ }
  intro r
  apply End.ext
  change F.obj.map (regularEnd A (.op (algebraMap k A r))).asHom = r • 𝟙 _
  refine (congrArg F.obj.map ?_).trans ((F.obj.map_smul r (𝟙 (regular A))).trans ?_)
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    exact (Algebra.commutes r (show A from a)).symm
  · rw [F.obj.map_id]

/-- Evaluation at the regular module, with its right action from functoriality. -/
def evaluation : RightExactEnd k A ⥤ CentralBimodule k A where
  obj F := ⟨F.obj.obj (regular A), evaluationAction k A F⟩
  map α := ⟨α.hom.app (regular A), fun a => α.hom.naturality (regularEnd A a).asHom⟩
  map_id _ := CentralBimodule.hom_ext rfl
  map_comp _ _ := CentralBimodule.hom_ext rfl

@[simp] theorem evaluation_obj_V (F : RightExactEnd k A) :
    ((evaluation k A).obj F).V = F.obj.obj (regular A) := rfl

@[simp] theorem evaluation_obj_action (F : RightExactEnd k A) (a : Aᵐᵒᵖ) :
    (((evaluation k A).obj F).action a).asHom =
      F.obj.map (regularEnd A a).asHom := rfl

@[simp] theorem evaluation_map_hom {F G : RightExactEnd k A} (α : F ⟶ G) :
    ((evaluation k A).map α).hom = α.hom.app (regular A) := rfl

instance evaluation_additive : (evaluation k A).Additive where map_add := rfl
instance evaluation_linear : (evaluation k A).Linear k where map_smul _ _ := rfl

/-- An intertwining map at the regular module has a unique extension. -/
theorem existsUnique_extension {F G : RightExactEnd k A}
    (p : (evaluation k A).obj F ⟶ (evaluation k A).obj G) :
    ∃! α : F ⟶ G, (evaluation k A).map α = p := by
  have := rightExactEnd_additive k A F
  have := rightExactEnd_additive k A G
  have := rightExactEnd_preserves k A F
  let T := presentation F.obj
  have comm (f : regular A ⟶ regular A) : F.obj.map f ≫ p.hom = p.hom ≫ G.obj.map f := by
    obtain ⟨a, ha⟩ := (regularEnd A).surjective (End.of f)
    rw [show f = (regularEnd A a).asHom from congrArg End.asHom ha.symm]
    exact p.comm a
  have desc (X : ModuleCat.{u} A) : ∃ t : F.obj.obj X ⟶ G.obj.obj X,
      ∀ x : regular A ⟶ X, F.obj.map x ≫ t = p.hom ≫ G.obj.map x := by
    let b := (Preadditive.leftComp (G.obj.obj X) p.hom).comp
      (G.obj.mapAddHom (X := regular A) (Y := X))
    apply (T.universal b ?_).exists
    intro a x
    change p.hom ≫ G.obj.map (a ≫ x) = F.obj.map a ≫ p.hom ≫ G.obj.map x
    rw [G.obj.map_comp, ← Category.assoc, ← comm, Category.assoc]
  choose t ht using desc
  have nat {X Y} (f : X ⟶ Y) : F.obj.map f ≫ t Y = t X ≫ G.obj.map f := by
    apply T.hom_ext
    intro x
    change F.obj.map x ≫ _ = F.obj.map x ≫ _
    rw [← F.obj.map_comp_assoc, ht, G.obj.map_comp, ← Category.assoc (F.obj.map x), ht,
      Category.assoc]
  have hP : t (regular A) = p.hom := by simpa using ht _ (𝟙 (regular A))
  refine ⟨ObjectProperty.homMk ⟨t, @nat⟩, CentralBimodule.hom_ext hP, fun β hβ => ?_⟩
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => T.hom_ext fun x => ?_)
  have e : β.hom.app (regular A) = p.hom := congrArg CentralBimodule.Hom.hom hβ
  exact (β.hom.naturality x).trans ((congrArg (· ≫ G.obj.map x) e).trans (ht X x).symm)

/-- The fully faithful part of the Eilenberg–Watts equivalence. -/
def evaluationFullyFaithful : (evaluation k A).FullyFaithful where
  preimage p := (existsUnique_extension k A p).choose
  map_preimage p := (existsUnique_extension k A p).choose_spec.1
  preimage_map α := ((existsUnique_extension k A ((evaluation k A).map α)).choose_spec.2 α rfl).symm

instance evaluation_full : (evaluation k A).Full := (evaluationFullyFaithful k A).full

instance evaluation_faithful : (evaluation k A).Faithful := (evaluationFullyFaithful k A).faithful

end Evaluation

namespace CentralBimodule
variable (M : CentralBimodule k A) {X Y : ModuleCat.{u} A}

/-- Apply the representable functor, then restrict its scalars via the right action. -/
def homFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  preadditiveCoyonedaObj M.V ⋙ ModuleCat.restrictScalars
    ((RingHom.op M.action.toRingHom).comp (RingEquiv.opOp A).toRingHom)

instance homFunctor_linear : M.homFunctor.Linear k where
  map_smul {X Y} f t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    let g : M.V ⟶ X := h
    change g ≫ (t • f) = (M.action (algebraMap k Aᵐᵒᵖ t)).asHom ≫ (g ≫ f)
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, End.smul_asHom,
      End.one_asHom, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

instance homFunctor_isRightAdjoint : M.homFunctor.IsRightAdjoint := by
  have : PreservesLimits M.homFunctor := by
    let U := CategoryTheory.forget (ModuleCat.{u} A)
    have : PreservesLimits (M.homFunctor ⋙ U) :=
      inferInstanceAs (PreservesLimits (coyoneda.obj (Opposite.op M.V)))
    exact preservesLimits_of_reflects_of_preserves _ U
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating.{u} (isCoseparator_coseparator _) _

end CentralBimodule

section EssentialSurjectivity
variable (M : CentralBimodule k A)

/-- Tensoring by M is the left adjoint to the module-valued Hom. -/
def leftTensor : RightExactEnd k A :=
  ⟨M.homFunctor.leftAdjoint,
    ⟨inferInstanceAs (PreservesFiniteColimits M.homFunctor.leftAdjoint),
      linear_of_right_adjoint k (Adjunction.ofIsRightAdjoint M.homFunctor)⟩,
    inferInstanceAs (PreservesFilteredColimits M.homFunctor.leftAdjoint)⟩

/-- Evaluation of the adjunction at the free rank-one module. -/
def adjointHom (Y : ModuleCat.{u} A) :
    ((leftTensor M).obj.obj (regular A) ⟶ Y) ≃ (M.V ⟶ Y) :=
  ((Adjunction.ofIsRightAdjoint M.homFunctor).homEquiv (regular A) Y).trans
    (elementEquiv (M.homFunctor.obj Y)).symm.toEquiv

theorem adjointHom_apply {Y : ModuleCat.{u} A} (f : (leftTensor M).obj.obj (regular A) ⟶ Y) :
    adjointHom M Y f = adjointHom M _ (𝟙 _) ≫ f := by
  let a := Adjunction.ofIsRightAdjoint M.homFunctor
  have e := a.homEquiv_naturality_right (X := regular A) (𝟙 _) f
  rw [Category.id_comp] at e
  exact congrArg (fun u => (elementEquiv (M.homFunctor.obj Y)).symm u) e

/-- Yoneda identifies M with its tensor product with the regular module. -/
def leftTensorRegularIso : M ≅ (evaluation k A).obj (leftTensor M) := by
  let i : M.V ≅ (leftTensor M).obj.obj (regular A) := {
    hom := adjointHom M _ (𝟙 _)
    inv := (adjointHom M _).symm (𝟙 _)
    hom_inv_id := by rw [← adjointHom_apply, Equiv.apply_symm_apply]
    inv_hom_id := by
      apply (adjointHom M _).injective
      rw [adjointHom_apply, ← Category.assoc, ← adjointHom_apply,
        Equiv.apply_symm_apply, Category.id_comp] }
  refine CentralBimodule.isoMk i ?_
  intro a
  let adj := Adjunction.ofIsRightAdjoint M.homFunctor
  change (M.action a).asHom ≫ adjointHom M _ (𝟙 _) =
    adjointHom M _ (𝟙 _) ≫ (leftTensor M).obj.map (regularEnd A a).asHom
  rw [← adjointHom_apply]
  let f := adj.homEquiv (regular A) _ (𝟙 _)
  have e := adj.homEquiv_naturality_left (regularEnd A a).asHom (𝟙 _)
  rw [Category.comp_id] at e
  refine Eq.trans ?_ (congrArg (fun u => (elementEquiv (M.homFunctor.obj _)).symm u) e).symm
  change (M.action a).asHom ≫ (show M.V ⟶ _ from f.hom 1) = f.hom (1 * a.unop)
  rw [one_mul]
  exact ((map_smul f.hom a.unop (1 : A)).symm.trans
    (congrArg f.hom (mul_one a.unop)))

variable (k A)

instance evaluation_essSurj : (evaluation k A).EssSurj where
  mem_essImage M := ⟨leftTensor M, ⟨(leftTensorRegularIso M).symm⟩⟩

instance evaluation_isEquivalence : (evaluation k A).IsEquivalence where

/-- Evaluation at A is the equivalence in the direction used by EGNO's proof. -/
def evaluationEquivalence : RightExactEnd k A ≌ CentralBimodule k A :=
  (evaluation k A).asEquivalence

/-- Tensoring by a bimodule is the inverse equivalence. -/
abbrev tensorFunctor : CentralBimodule k A ⥤ RightExactEnd k A :=
  (evaluationEquivalence k A).inverse

variable {k A}

/-- Bimodule identification of the coefficient, natural in M. -/
def coefficient : M ≅ (evaluation k A).obj ((tensorFunctor k A).obj M) :=
  ((evaluationEquivalence k A).counitIso.app M).symm

variable (k A)

instance tensorFunctor_linear : (tensorFunctor k A).Linear k := by
  let e := evaluationEquivalence k A
  have : e.functor.Linear k := inferInstanceAs ((evaluation k A).Linear k)
  exact inferInstanceAs (e.inverse.Linear k)

end EssentialSurjectivity

section Monoidal
variable (k A)
instance bimoduleMonoidalCategory : MonoidalCategory (CentralBimodule k A) :=
  Monoidal.transport (evaluationEquivalence k A)

/-- Tensoring and evaluation at A are quasi-inverse in this order. -/
abbrev monoidalEquivalence : CentralBimodule k A ≌ RightExactEnd k A :=
  (evaluationEquivalence k A).symm

instance tensorFunctor_monoidal : (tensorFunctor k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).inverse.Monoidal

instance evaluation_monoidal : (evaluation k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).functor.Monoidal

instance monoidalEquivalence_functor : (monoidalEquivalence k A).functor.Monoidal :=
  tensorFunctor_monoidal k A

instance monoidalEquivalence_inverse : (monoidalEquivalence k A).inverse.Monoidal :=
  evaluation_monoidal k A

/-- EGNO 2.5.5. The unit and counit are monoidal natural isomorphisms. -/
instance monoidalEquivalence_isMonoidal : (monoidalEquivalence k A).IsMonoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).symm.IsMonoidal

theorem tensorUnit_V : (𝟙_ (CentralBimodule k A)).V = regular A := rfl

theorem tensorUnit_action (a : Aᵐᵒᵖ) :
    ((𝟙_ (CentralBimodule k A)).action a).asHom = (regularEnd A a).asHom := rfl

end Monoidal

section Balanced
variable (M : CentralBimodule k A)

/-- The equivalence is monoidal for the usual tensor product over A. The
pure tensors, with both outer actions and functoriality, are described below. -/
theorem eilenbergWatts (K B : Type u) [Field K] [Ring B] [Algebra K B] :
    (monoidalEquivalence K B).IsMonoidal ∧ (tensorFunctor K B).Linear K ∧
      (evaluation K B).Linear K :=
  ⟨monoidalEquivalence_isMonoidal K B, tensorFunctor_linear K B, evaluation_linear K B⟩

/-- The universal balanced map into the value of the tensor functor. -/
def tensorPresentation : TensorPresentation (regular A) ((tensorFunctor k A).obj M).obj := by
  let G := (tensorFunctor k A).obj M
  have : G.obj.Additive := rightExactEnd_additive k A G
  have := rightExactEnd_preserves k A G
  let e := (CentralBimodule.forget k A).mapIso (coefficient M)
  let act := M.action.toRingHom.comp (regularEnd A).symm.toRingHom
  apply (presentation G.obj).changeCoefficient e act
  intro a
  obtain ⟨r, rfl⟩ := (regularEnd A).surjective a
  change (M.action ((regularEnd A).symm (regularEnd A r))).asHom ≫ (coefficient M).hom.hom =
    (coefficient M).hom.hom ≫ G.obj.map (regularEnd A r).asHom
  rw [RingEquiv.symm_apply_apply]
  exact (coefficient M).hom.comm r

/-- The map sending x to (m ↦ m ⊗ x). -/
def tensorIncl (X : ModuleCat.{u} A) :
    X →+ (M.V ⟶ ((tensorFunctor k A).obj M).obj.obj X) :=
  ((tensorPresentation M).pair X).comp (elementEquiv X).toAddMonoidHom

theorem tensorIncl_eq (X : ModuleCat.{u} A) (x : X) :
    tensorIncl M X x =
      (coefficient M).hom.hom ≫ ((tensorFunctor k A).obj M).obj.map (elementEquiv X x) := rfl

theorem tensorIncl_balance (X : ModuleCat.{u} A) (x : X) (a : A) :
    tensorIncl M X (a • x) = (M.action (.op a)).asHom ≫ tensorIncl M X x := by
  let G := (tensorFunctor k A).obj M
  rw [tensorIncl_eq, tensorIncl_eq, ← regularEnd_comp, G.obj.map_comp]
  exact ((coefficient M).hom.comm_assoc (.op a) (G.obj.map (elementEquiv X x))).symm

@[reassoc]
theorem tensorIncl_naturality {X Z : ModuleCat.{u} A} (x : X) (f : X ⟶ Z) :
    tensorIncl M X x ≫ ((tensorFunctor k A).obj M).obj.map f =
      tensorIncl M Z (f.hom x) := by
  have e : elementEquiv X x ≫ f = elementEquiv Z (f.hom x) :=
    ModuleCat.hom_ext (LinearMap.ext fun a => map_smul f.hom a x)
  rw [tensorIncl_eq, tensorIncl_eq, Category.assoc, ← Functor.map_comp, e]

/-- The inverse to evaluation is tensor product over A, including its universal property. -/
theorem tensorIncl_universal {X Y : ModuleCat.{u} A} (b : X →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (x : X), b (a • x) = (M.action (.op a)).asHom ≫ b x) :
    ∃! g : ((tensorFunctor k A).obj M).obj.obj X ⟶ Y, ∀ x, tensorIncl M X x ≫ g = b x := by
  let c := b.comp (elementEquiv X).symm.toAddMonoidHom
  have val (x : X) : c (elementEquiv X x) = b x := by simp [c]
  have h (a : regular A ⟶ regular A) (u : regular A ⟶ X) :
      c (a ≫ u) = ((tensorPresentation M).action (.of a)).asHom ≫ c u := by
    obtain ⟨r, hr⟩ := (regularEnd A).surjective (End.of a)
    obtain ⟨x, rfl⟩ := (elementEquiv X).surjective u
    have eq : a = (regularEnd A r).asHom := congrArg End.asHom hr.symm
    have comp : (regularEnd A r).asHom ≫ elementEquiv X x = elementEquiv X (r.unop • x) :=
      regularEnd_comp X x r.unop
    rw [eq, comp, val, val]
    change _ = (M.action ((regularEnd A).symm (regularEnd A r))).asHom ≫ b x
    rw [RingEquiv.symm_apply_apply]
    exact hb r.unop x
  obtain ⟨g, hg, uniq⟩ := (tensorPresentation M).universal c h
  refine ⟨g, fun x => (hg (elementEquiv X x)).trans (val x), fun f hf => uniq f ?_⟩
  intro u
  obtain ⟨x, rfl⟩ := (elementEquiv X).surjective u
  exact (hf x).trans (val x).symm

variable {M} {N : CentralBimodule k A}

@[reassoc]
theorem coefficient_naturality (p : M ⟶ N) :
    (coefficient M).hom.hom ≫ ((tensorFunctor k A).map p).hom.app (regular A) =
      p.hom ≫ (coefficient N).hom.hom :=
  congrArg CentralBimodule.Hom.hom
    ((evaluationEquivalence k A).counitIso.inv.naturality p).symm

/-- A bimodule map induces the expected map on pure tensors. -/
@[reassoc]
theorem tensorIncl_map (p : M ⟶ N) (X : ModuleCat.{u} A) (x : X) :
    tensorIncl M X x ≫ ((tensorFunctor k A).map p).hom.app X = p.hom ≫ tensorIncl N X x := by
  rw [tensorIncl_eq, tensorIncl_eq, Category.assoc, NatTrans.naturality,
    ← Category.assoc, coefficient_naturality, Category.assoc]

variable (M N : CentralBimodule k A)

/-- Evaluate the inner tensor functor at A before applying the outer one. -/
def tensorObjIso : ((tensorFunctor k A).obj M).obj.obj N.V ≅ (M ⊗ N).V :=
  ((tensorFunctor k A).obj M).obj.mapIso ((CentralBimodule.forget k A).mapIso (coefficient N))

/-- The canonical family of left-linear maps m ↦ m ⊗ n. -/
def relativePair : N.V →+ (M.V ⟶ (M ⊗ N).V) :=
  (Preadditive.rightComp M.V (tensorObjIso M N).hom).comp (tensorIncl M N.V)

theorem relativePair_eq (y : N.V) :
    relativePair M N y = tensorIncl M N.V y ≫ (tensorObjIso M N).hom := rfl

theorem relativePair_balance (y : N.V) (a : A) :
    relativePair M N (a • y) = (M.action (.op a)).asHom ≫ relativePair M N y := by
  rw [relativePair_eq, tensorIncl_balance, Category.assoc, relativePair_eq]

theorem tensorObjIso_comm (a : Aᵐᵒᵖ) :
    ((tensorFunctor k A).obj M).obj.map (N.action a).asHom ≫ (tensorObjIso M N).hom =
      (tensorObjIso M N).hom ≫ ((M ⊗ N).action a).asHom := by
  let F := ((tensorFunctor k A).obj M).obj
  change F.map _ ≫ F.map (coefficient N).hom.hom =
    F.map (coefficient N).hom.hom ≫ F.map (((evaluation k A).obj
      ((tensorFunctor k A).obj N)).action a).asHom
  rw [← F.map_comp, ← F.map_comp, (coefficient N).hom.comm]

/-- The outer right action is the given action on N. -/
@[reassoc]
theorem relativePair_action (a : Aᵐᵒᵖ) (y : N.V) :
    relativePair M N ((N.action a).asHom.hom y) =
      relativePair M N y ≫ ((M ⊗ N).action a).asHom := by
  rw [relativePair_eq, relativePair_eq, ← tensorIncl_naturality, Category.assoc,
    tensorObjIso_comm, Category.assoc]

/-- This is the usual balanced tensor product on the underlying left modules. -/
theorem relativePair_universal {Y : ModuleCat.{u} A} (b : N.V →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y) :
    ∃! g : (M ⊗ N).V ⟶ Y, ∀ y, relativePair M N y ≫ g = b y := by
  obtain ⟨g, hg, uniq⟩ := tensorIncl_universal M b hb
  refine ⟨(tensorObjIso M N).inv ≫ g, fun y => ?_, fun f hf => ?_⟩
  · rw [relativePair_eq, Category.assoc, Iso.hom_inv_id_assoc, hg]
  · apply (cancel_epi (tensorObjIso M N).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply uniq
    intro y
    rw [← Category.assoc]
    exact hf y

/-- Two maps out of the tensor product agree if they agree on pure tensors. -/
theorem relativePair_ext {Y : ModuleCat.{u} A} {f g : (M ⊗ N).V ⟶ Y}
    (h : ∀ y, relativePair M N y ≫ f = relativePair M N y ≫ g) : f = g := by
  let b := (Preadditive.rightComp M.V g).comp (relativePair M N)
  have hb (a : A) (y : N.V) : b (a • y) = (M.action (.op a)).asHom ≫ b y := by
    change relativePair M N (a • y) ≫ g = _ ≫ relativePair M N y ≫ g
    rw [relativePair_balance, Category.assoc]
  exact (relativePair_universal M N b hb).unique h (fun _ => rfl)

/-- Right equivariance descends uniquely to a bimodule map. -/
theorem relativePair_bimodule {P : CentralBimodule k A} (b : N.V →+ (M.V ⟶ P.V))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y)
    (hr : ∀ (a : Aᵐᵒᵖ) (y : N.V), b ((N.action a).asHom.hom y) = b y ≫ (P.action a).asHom) :
    ∃! g : M ⊗ N ⟶ P, ∀ y, relativePair M N y ≫ g.hom = b y := by
  obtain ⟨g, hg, uniq⟩ := relativePair_universal M N b hb
  refine ⟨⟨g, fun a => relativePair_ext M N (fun y => ?_)⟩, hg,
    fun f hf => CentralBimodule.hom_ext (uniq f.hom hf)⟩
  rw [← Category.assoc, ← relativePair_action, hg, hr, ← Category.assoc, hg]

variable {M N} {M' N' : CentralBimodule k A}

theorem tensorObjIso_naturality (p : M ⟶ M') (q : N ⟶ N') :
    (tensorObjIso M N).hom ≫ (p ⊗ₘ q).hom =
      ((tensorFunctor k A).map p).hom.app N.V ≫
        ((tensorFunctor k A).obj M').obj.map q.hom ≫ (tensorObjIso M' N').hom := by
  let F := ((tensorFunctor k A).obj M).obj
  let F' := ((tensorFunctor k A).obj M').obj
  let α := ((tensorFunctor k A).map p).hom
  let β := ((tensorFunctor k A).map q).hom
  change F.map (coefficient N).hom.hom ≫ (β ◫ α).app (regular A) =
    α.app N.V ≫ F'.map q.hom ≫ F'.map (coefficient N').hom.hom
  rw [NatTrans.hcomp_app]
  refine (α.naturality_assoc (coefficient N).hom.hom (F'.map (β.app (regular A)))).trans ?_
  apply congrArg (α.app N.V ≫ ·)
  exact (F'.map_comp _ _).symm.trans
    ((congrArg F'.map (coefficient_naturality q)).trans (F'.map_comp _ _))

/-- The tensor of morphisms sends m ⊗ n to p(m) ⊗ q(n). -/
@[reassoc]
theorem relativePair_tensorHom (p : M ⟶ M') (q : N ⟶ N') (y : N.V) :
    relativePair M N y ≫ (p ⊗ₘ q).hom = p.hom ≫ relativePair M' N' (q.hom.hom y) := by
  rw [relativePair_eq, Category.assoc, tensorObjIso_naturality, tensorIncl_map_assoc,
    tensorIncl_naturality_assoc, relativePair_eq]

end Balanced
end CatLib.ModuleEilenbergWatts
