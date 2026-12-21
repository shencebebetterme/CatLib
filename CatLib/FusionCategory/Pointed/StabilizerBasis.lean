/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:06:30 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerOperators

/-! # The stabilizer endomorphisms of the induced bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open GroupIndicator MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω} (g : G)
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "S" => stabilizerAt P.H g
local notation "M" => RightModules P.alg.X
local notation "W" => LeftActionModules (RightModules P.alg.X) P.alg.X
local notation "V" => Functor.obj (Monad.free (rightModuleMonad P.alg.X)) (L g)
local notation "J" => leftActionMonad (RightModules P.alg.X) P.alg.X
local notation "I" => Functor.obj (Monad.free (J)) (V)
local notation "E" => Bimodule.actionModuleEquivalence P.alg P.alg

attribute [local instance] preservesLeft

omit [Finite G] in
theorem back_eq (s : S) : s.val.val * (g*(back g s).val) = g :=
  (mul_assoc ..).symm.trans (back_slide g s)

/-- Choose the stabilizer isomorphism by its representing vector. -/
def lineMap (s : S) : V ⟶ L s.val.val ⊙ₗ (V) :=
  (point g (L s.val.val ⊙ₗ (V))).symm ((ω s.val g (back g s) : k) •
    pureTensor (L s.val.val).obj (V).A.obj (back_eq g s)
      (lineVector s.val.val) (rightVector g s))

def inclusion (a : P.H) : L a.val ⟶ P.alg.X :=
  basisInclusion P.H (Set.toFinite _) a

def operator (s : S) : I ⟶ I :=
  ((J).adj.homEquiv _ _).symm (lineMap g s ≫ inclusion s.val ⊵ₗ (V))

theorem extension_underlying {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
    (X : RightModules A.X) (Y : LeftActionModules (RightModules A.X) A.X)
    (f : (leftActionMonad (RightModules A.X) A.X).free.obj X ⟶ Y) :
    f.f.f = A.X ◁ (((leftActionMonad (RightModules A.X) A.X).adj.homEquiv X Y f).f) ≫ Y.a.f := by
  let J' := leftActionMonad (RightModules A.X) A.X
  have w (b : X ⟶ Y.A) : ((J'.adj.homEquiv X Y).symm b).f = A.X ⊴ₗ b ≫ Y.a := by
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  have e := w (J'.adj.homEquiv X Y f)
  rw [Equiv.symm_apply_apply] at e
  rw [← id_tensorHom]
  exact congrArg (fun m : A.X ⊙ₗ X ⟶ Y.A => m.f) e

theorem evaluation_operator (s : S) {Y : W} (f : I ⟶ Y) :
    evaluation g Y (operator g s ≫ f) =
      stabilizerAction ((E).inverse.obj Y) g s (evaluation g Y f) := by
  let b := (J).adj.homEquiv (V) Y f
  let v := point g Y.A b
  have z := middle_assoc ((E).inverse.obj Y) s.val (back g s) (x := g)
    rfl (back_slide g s) rfl (back_eq g s) v
  change point g Y.A ((J).adj.homEquiv (V) Y (operator g s ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_right,operator,Equiv.apply_symm_apply,
    Category.assoc,point_comp,lineMap,LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ z.symm
  change (f.f.f.hom.app ⟨g⟩ (((inclusion s.val).hom ⊗ₘ 𝟙 (V).A.obj).app ⟨g⟩
    ((ω s.val g (back g s) : k) • pureTensor (L s.val.val).obj (V).A.obj (back_eq g s)
      (lineVector s.val.val) (rightVector g s)))) = _
  rw [map_smul,map_smul,tensorHom_pureTensor]
  have d : (inclusion s.val).hom.app _ (lineVector s.val.val) = P.basis s.val := fromLine_vector _
  rw [d]
  rw [extension_underlying P.alg (V) Y f]
  change (ω s.val g (back g s) : k) • Y.a.f.hom.app ⟨g⟩ ((P.alg.X.obj ◁ b.f.hom).app ⟨g⟩
    (pureTensor P.alg.X.obj (V).A.obj (back_eq g s) (P.basis s.val) (rightVector g s))) = _
  have w := whiskerLeft_pureTensor P.alg.X.obj (V).A.obj (back_eq g s) b.f.hom
    (P.basis s.val) (rightVector g s)
  have d' := congrArg (pureTensor P.alg.X.obj Y.A.A.obj (back_eq g s) (P.basis s.val))
    (rightVector_map g s Y b)
  exact congrArg (fun a => (ω s.val g (back g s) : k) • Y.a.f.hom.app ⟨g⟩ a) (w.trans d')


theorem operator_iso (s : S) : IsIso (operator g s) := by
  let i := evaluation g (I)
  let r := stabilizerAction ((E).inverse.obj (I)) g s
  have e (f : I ⟶ I) : i (operator g s ≫ f) = r (i f) := evaluation_operator g s f
  let f := i.symm (r.symm (i (𝟙 _)))
  have l : operator g s ≫ f = 𝟙 _ := i.injective (by rw [e]; simp [f])
  have inj : Function.Injective (fun j : I ⟶ I => operator g s ≫ j) := by
    intro a b w
    apply i.injective
    apply r.injective
    rw [← e,← e]
    exact congrArg i w
  refine ⟨f,l,inj ?_⟩
  dsimp only
  rw [← Category.assoc,l,Category.id_comp,Category.comp_id]

theorem operator_comp (s t : Sᵐᵒᵖ) :
    operator g t.unop ≫ operator g s.unop =
      (scalar P g s t : k) • operator g (s*t).unop := by
  apply (evaluation g (I)).injective
  rw [map_smul,evaluation_operator,scalar_eq]
  have w (a : S) : evaluation g (I) (operator g a) =
      stabilizerAction ((E).inverse.obj (I)) g a (evaluation g (I) (𝟙 _)) := by
    simpa only [Category.comp_id] using evaluation_operator g a (𝟙 (I))
  rw [w,action_mul,w]
  rfl

theorem operator_one (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1) :
    operator g (1 : S) = 𝟙 _ := by
  let := operator_iso g (1 : S)
  apply (cancel_epi (operator g (1 : S))).mp
  rw [Category.comp_id]
  simpa only [MulOpposite.unop_one,one_mul,(scalar_one g n u (1 : Sᵐᵒᵖ)).1,Units.val_one,one_smul]
    using operator_comp g (1 : Sᵐᵒᵖ) 1


variable [IsAlgClosed k]

theorem lineMap_ne_zero (s : S) : lineMap g s ≠ 0 := by
  intro z
  have op : operator g s = 0 := by
    change LinearAdjunction.homEquiv k (J).adj (V) (I) _ = _
    rw [z,zero_comp,map_zero]
  obtain ⟨_,⟨b⟩⟩ := exists_projective_basis (hω := hω) (hψ := P.law) g
  let := operator_iso g s
  have nz : (𝟙 (I)) ≠ 0 := by rw [← b.one]; exact b.basis.ne_zero 1
  exact nz (zero_of_epi_comp (operator g s) (by rw [Category.comp_id,op]))

theorem exists_operator_basis :
    ∃ b : Module.Basis Sᵐᵒᵖ k (I ⟶ I), ∀ s, b s = operator g s.unop := by
  let := Fintype.ofFinite P.H
  let LL (a : P.H) : T := L a.val
  let := freeAt_simple (hω := hω) (hψ := P.law) g
  let (a : P.H) : Simple (LL a ⊙ₗ (V)) := by
    let := (isTensorInvertible_of_groupFamily (homogeneousLine ω hω)
      (lineUnitIso ω hω) (GradedVec.lineTensorIso k) a.val).isEquivalence_actionLeft M
    exact simple_obj (actionLeft M (L a.val)) (V)
  let := Functor.additive_of_preserves_binary_products (actionRight T (V))
  obtain ⟨p,hp,off,total⟩ := basis_presentation P.H hω P.ψ P.law
  let U := actionRight T (V)
  let i (s : S) : V ≅ LL s.val ⊙ₗ (V) := by
    let := (isIso_iff_nonzero (lineMap g s)).mpr (lineMap_ne_zero g s)
    exact asIso (lineMap g s)
  obtain ⟨b,hb⟩ := exists_supportedHomBasis k (fun a => LL a ⊙ₗ (V))
    (fun a => U.map (inclusion a)) (fun a => U.map (p a))
    (fun a => by rw [← U.map_comp,show inclusion a ≫ p a = 𝟙 (LL a) from hp a]; exact U.map_id _)
    (fun a b ne => by rw [← U.map_comp,show inclusion a ≫ p b = 0 from off a b ne,U.map_zero])
    (by simp only [inclusion,← U.map_comp,← U.map_sum,total,U.map_id])
    (S : Set P.H) (fun a => (stabilizerAt_iff (hω := hω) (hψ := P.law) g a).mp) i
  let e := LinearAdjunction.homEquiv k (J).adj (V) (I)
  refine ⟨(b.map e).reindex (MulOpposite.opEquiv : S ≃ Sᵐᵒᵖ),fun s => ?_⟩
  simp only [Module.Basis.reindex_apply,Module.Basis.map_apply,hb]
  rfl

theorem exists_explicit_basis (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1) :
    ∃ b : ProjectiveEndBasis (I) (scalar P g), ∀ s, b.basis s = operator g s.unop := by
  obtain ⟨b,e⟩ := exists_operator_basis (P := P) g
  refine ⟨⟨b,?_,?_,?_⟩,e⟩
  · rw [e,MulOpposite.unop_one,operator_one g n u]
  · intro x y
    rw [e,e,e,operator_comp]
  · intro x
    rw [e]
    exact operator_iso g _

end CatLib.GelakiNaidu
