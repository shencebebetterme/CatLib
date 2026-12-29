/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:34:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingPresentation
public import CatLib.FusionCategory.Frobenius.LinkingOrbit

/-! # Simultaneous linking of two modules and the regular action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita
open TwoCategory TwoCategory.ModCat LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

/-- One simultaneous choice of the three corners. -/
structure Triple (M N : Modules C) where
  A : Type 1
  [cat : Category.{0} A]
  [fusion : MultifusionCategory ℂ A]
  U : A
  V : A
  W : A
  [su : Simple U]
  [sv : Simple V]
  [sw : Simple W]
  u : Retract U (𝟙_ A)
  v : Retract V (𝟙_ A)
  w : Retract W (𝟙_ A)
  src : ModuleLink C M.carrier u v
  tgt : ModuleLink C N.carrier u w
  base_eq : src.base = tgt.base
  cells : (M ⟶ N) ≌ Block v w
  value (F : M ⟶ N) (m : M) :
    tgt.image (F.obj.toFunctor.obj m) ≅ src.image m ⊗ (cells.functor.obj F).obj
  inverse (F : M ⟶ N) :
    (∃ G : N ⟶ M, Nonempty (F ≫ G ≅ 𝟙 M) ∧ Nonempty (G ≫ F ≅ 𝟙 N)) ↔
    ∃ Y : Block w v, Nonempty ((cells.functor.obj F).obj ⊗ Y.obj ≅ V) ∧
      Nonempty (Y.obj ⊗ (cells.functor.obj F).obj ≅ W)

attribute [instance] Triple.cat Triple.fusion Triple.su Triple.sv Triple.sw

variable (M N : Modules C)

def tripleFamily : Fin 3 → Modules C
  | 0 => regular ℂ C
  | 1 => M
  | 2 => N

def triplePoint (D : Fin 3 → Modules C) (b : Fin 3) : Point (D b) (sum D) where
  i := inclusion D b
  p := projection D b
  a := inclusionAdjunction D b
  unitIso := (inclusionProjection D b).isIso_inv

def value (F : M ⟶ N) (m : M) :
    (regularHom N).inverse.obj (F.obj.toFunctor.obj m) ≅ (regularHom M).inverse.obj m ≫ F := by
  apply (regularHom N).fullyFaithfulFunctor.preimageIso
  exact (regularHom N).counitIso.app _ ≪≫ F.obj.toFunctor.mapIso ((regularHom M).counitIso.app m).symm

section
variable {M N} [SimpleObject M] [SimpleObject N]
    {S : Modules C} (x : Point (regular ℂ C) S) (y : Point M S) (z : Point N S)
    (h : IsZero (x.i ≫ y.p)) (k : IsZero (x.i ≫ z.p))
    {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    (E : (S ⟶ S) ≌ A) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]

include h k in
def assembleThree : Triple M N := by
  let : SimpleObject (regular ℂ C) := (simple_regular_iff ℂ C).mpr (FusionCategory.simpleUnit ℂ)
  let := x.unit_simple E
  let := y.unit_simple E
  let := z.unit_simple E
  refine {
    A := A, U := x.unit E, V := y.unit E, W := z.unit E,
    u := x.cut E, v := y.cut E, w := z.cut E,
    src := (assemble x y h E).link, tgt := (assemble x z k E).link,
    base_eq := rfl, cells := y.equiv z E,
    value := fun F m => (x.real z E).mapIso (value M N F m) ≪≫
      (x.mul y z E ((regularHom M).inverse.obj m) F).symm
    inverse := ?_ }
  intro F
  constructor
  · rintro ⟨G,⟨r⟩,⟨s⟩⟩
    exact ⟨(z.equiv y E).functor.obj G,
      ⟨y.mul z y E F G ≪≫ (y.real y E).mapIso r⟩,
      ⟨z.mul y z E G F ≪≫ (z.real z E).mapIso s⟩⟩
  rintro ⟨Y,⟨r⟩,⟨s⟩⟩
  let G := (z.equiv y E).inverse.obj Y
  let e : (z.real y E).obj G ≅ Y.obj := (block (z.cut E) (y.cut E)).ι.mapIso
    ((z.equiv y E).counitIso.app Y)
  refine ⟨G,⟨?_⟩,⟨?_⟩⟩
  · apply (y.equiv y E).fullyFaithfulFunctor.preimageIso
    exact (block (y.cut E) (y.cut E)).isoMk
      ((y.mul z y E F G).symm ≪≫ whiskerLeftIso _ e ≪≫ r)
  · apply (z.equiv z E).fullyFaithfulFunctor.preimageIso
    exact (block (z.cut E) (z.cut E)).isoMk
      ((z.mul y z E G F).symm ≪≫ whiskerRightIso e _ ≪≫ s)

end

def triple [SimpleObject M] [SimpleObject N] : Triple M N := by
  let D := tripleFamily M N
  let S := sum D
  let x : Point (regular ℂ C) S := triplePoint D 0
  let y : Point M S := triplePoint D 1
  let z : Point N S := triplePoint D 2
  have h : IsZero (x.i ≫ y.p) := offDiagonal D 0 1 (by decide)
  have k : IsZero (x.i ≫ z.p) := offDiagonal D 0 2 (by decide)
  let := endMultifusion ℂ S
  apply Classical.choice
  obtain ⟨A,c,f,E,lin,⟨mon⟩⟩ := MultifusionCategory.exists_standard_model ℂ (S ⟶ S)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨assembleThree x y z h k E⟩

/-- A two-sided module inverse is equivalent to index one. For the
forward direction the inverse must be the dual by Schur's lemma. -/
theorem Triple.inverse_iff {M N : Modules C} (L : Triple M N) (F : M ⟶ N)
    [Simple (L.cells.functor.obj F)] :
    (∃ G : N ⟶ M, Nonempty (F ≫ G ≅ 𝟙 M) ∧ Nonempty (G ≫ F ≅ 𝟙 N)) ↔
      fusionFPDim ℂ (homObj (L.cells.functor.obj F) (L.cells.functor.obj F)) = 1 := by
  let Z := L.cells.functor.obj F
  let := simple_underlying L.v L.w Z
  let := oppositeSimple Z
  rw [L.inverse]
  constructor
  · rintro ⟨Y,⟨r⟩,⟨s⟩⟩
    let : Simple (𝟙_ (Block L.v L.v)) := FusionCategory.simpleUnit ℂ
    let := simple_factor Z Y (𝟙_ (Block L.v L.v)) r.symm
    let := simple_underlying L.w L.v Y
    let := simple_rightDual ℂ Z.obj
    let p : Y.obj ⊗ Z.obj ⟶ 𝟙_ L.A := s.hom ≫ L.w.i
    have hp : p ≠ 0 := by
      intro h
      apply id_nonzero L.W
      simpa [p,L.w.retract] using congrArg (fun f => s.inv ≫ f ≫ L.w.r) h
    let t := tensorRightHomLinearEquiv ℂ Y.obj Z.obj (Z.objᘁ : L.A) (𝟙_ L.A)
    have ht : t p ≠ 0 := (map_ne_zero_iff t t.injective).mpr hp
    let := Simple.of_iso (λ_ (Z.objᘁ : L.A))
    let := isIso_of_hom_simple ht
    let d : Y.obj ≅ (Z.objᘁ : L.A) := asIso (t p) ≪≫ λ_ _
    exact (end_one Z).mpr ⟨(block L.v L.v).isoMk (whiskerLeftIso _ d.symm ≪≫ r)⟩
  intro h
  obtain ⟨r⟩ := (end_one Z).mp h
  obtain ⟨s⟩ := (end_one (opposite Z)).mp ((Local.end_symmetry L.v L.w Z).symm.trans h)
  let a := (block L.v L.w).ι.mapIso (oppositeOpposite Z)
  exact ⟨opposite Z,⟨(block L.v L.v).ι.mapIso r⟩,
    ⟨whiskerLeftIso _ a.symm ≪≫ (block L.w L.w).ι.mapIso s⟩⟩

end CatLib.Frobenius.Linking
