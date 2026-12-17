/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:52:45 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.AveragingShift
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator
public import CatLib.FusionCategory.Deformation.FormalAssociator

/-! # Ocneanu rigidity for the conventional third cohomology

Write a three-cochain as a variation `c(X,Y,Z)` of the associator.
To average the last variable, first return to the left-associated tensor
product by composing with `α⁻¹`. Averaging the five terms of the linearized
pentagon gives `c = d₂(-b)` for the resulting two-cochain `b`.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §§2 and 7.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Scalar multiplication commutes with integration, `∫ r • t = r • ∫ t`. -/
theorem Averages.smul {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [HasSplitCentralUnit k C]
    [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    {F : C ⥤ D} [F.Monoidal] {P Q : D}
    {t : ∀ X, P ⊗ F.obj X ⟶ Q ⊗ F.obj X} {a : P ⟶ Q}
    (h : Averages k F t a) (r : k) : Averages k F (fun X => r • t X) (r • a) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨r • f, ?_, ?_⟩
  · intro X
    dsimp only
    rw [← hf]
    simp [evaluateAt]
  · simp [integrate]

namespace AssociatorCochain
section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] (c : AssociatorCochain C)

/-- A three-cochain in endomorphism coordinates, `c(X,Y,Z) ≫ α⁻¹`. -/
def endComponent (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  c.atTriple X Y Z ≫ (α_ X Y Z).inv

/-- The endomorphism coordinates are natural in all three inputs. -/
theorem endComponent_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ c.endComponent X' Y' Z' =
      c.endComponent X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [endComponent,endComponent,← Category.assoc,c.natural,Category.assoc,
    associator_inv_naturality,Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [CommRing k]
    [Linear k C] [MonoidalLinear k C]

/-- The five faces of a closed three-cochain after identifying the common
target with `(W ⊗ (X ⊗ Y)) ⊗ Z`. The last tensor factor is now exposed. -/
theorem closed_faces (hc : d₃ C k c = 0) (W X Y Z : C) :
    c.atTriple W X Y ▷ Z +
      (α_ W X Y).hom ▷ Z ≫ c.endComponent W (X ⊗ Y) Z +
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫
        W ◁ c.endComponent X Y Z ≫ (α_ W (X ⊗ Y) Z).inv =
    c.endComponent (W ⊗ X) Y Z ≫ (α_ W X Y).hom ▷ Z +
      ((α_ (W ⊗ X) Y Z).hom ≫ c.endComponent W X (Y ⊗ Z) ≫ (α_ (W ⊗ X) Y Z).inv) ≫
        (α_ W X Y).hom ▷ Z := by
  have eq := congrFun (congrFun (congrFun (congrFun hc W) X) Y) Z
  simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at eq
  apply (cancel_mono ((α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom)).mp
  simp only [Preadditive.add_comp,endComponent,whiskerLeft_comp,Category.assoc,pentagon,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,whiskerLeft_inv_hom,Category.comp_id]
  exact eq

end Monoidal

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [HasSplitCentralUnit k C] (c : AssociatorCochain C)

/-- Averaging `c(X,Y,Z) ≫ α⁻¹` over `Z` gives a natural two-cochain in `X,Y`. -/
theorem exists_two_average :
    ∃ b : TwoCochain (𝟭 C), ∀ X Y, Averages k (𝟭 C) (c.endComponent X Y) (b.atTensor X Y) := by
  have ex (X Y : C) : ∃ a, Averages k (𝟭 C) (c.endComponent X Y) a := by
    apply exists_average
    intro Z Z' f
    simpa only [id_tensorHom,whiskerLeft_id] using! c.endComponent_natural (𝟙 X) (𝟙 Y) f
  choose b hb using ex
  have nat {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
      (f ⊗ₘ g) ≫ b X' Y' = b X Y ≫ (f ⊗ₘ g) := by
    apply ((hb X' Y').precomp (f ⊗ₘ g)).unique
    apply ((hb X Y).postcomp (f ⊗ₘ g)).congr
    intro Z
    simpa only [tensorHom_id] using! (c.endComponent_natural f g (𝟙 Z)).symm
  let t : TwoCochain (𝟭 C) := {
    app X := {
      app Y := b X Y
      naturality := by
        intro Y Y' g
        simpa only [id_tensorHom] using! nat (𝟙 X) g }
    naturality := by
      intro X X' f
      ext Y
      simpa only [tensorHom_id] using! nat f (𝟙 Y) }
  exact ⟨t,hb⟩

/-- The partial average `b(X,Y) = ∫_Z c(X,Y,Z) ≫ α⁻¹`. -/
def averageLast : TwoCochain (𝟭 C) := (exists_two_average k c).choose

theorem averages_last (X Y : C) :
    Averages k (𝟭 C) (c.endComponent X Y) ((averageLast k c).atTensor X Y) :=
  (exists_two_average k c).choose_spec X Y

/-- Averaging the last argument is a `k`-linear map `C³ → C²`. -/
def averageLastLinear : AssociatorCochain C →ₗ[k] TwoCochain (𝟭 C) where
  toFun := averageLast k
  map_add' x y := by
    ext X Y
    apply (averages_last k (x + y) X Y).unique
    apply ((averages_last k x X Y).add (averages_last k y X Y)).congr
    intro Z
    simp [endComponent, atTriple]
  map_smul' r x := by
    ext X Y
    apply (averages_last k (r • x) X Y).unique
    apply ((averages_last k x X Y).smul r).congr
    intro Z
    simp [endComponent, atTriple]

/-- Averaging the linearized pentagon gives the homotopy identity
`c + α ≫ (b(X,Y ⊗ Z) + X ◁ b(Y,Z)) = (b(X ⊗ Y,Z) + b(X,Y) ▷ Z) ≫ α`. -/
theorem average_closed_faces (hc : d₃ C k c = 0) (W X Y : C) :
    let b := averageLast k c
    c.atTriple W X Y + (α_ W X Y).hom ≫ b.atTensor W (X ⊗ Y) +
      (α_ W X Y).hom ≫ W ◁ b.atTensor X Y =
      b.atTensor (W ⊗ X) Y ≫ (α_ W X Y).hom +
      b.atTensor W X ▷ Y ≫ (α_ W X Y).hom := by
  let a := (α_ W X Y).hom
  have h₀ := averages_const k (𝟭 C) (c.atTriple W X Y)
  have h₁ := (averages_last k c W (X ⊗ Y)).precomp a
  have h₂ := ((averages_last k c X Y).whiskerLeft W).precomp a
  have h₃ := (averages_last k c (W ⊗ X) Y).postcomp a
  have h₄ := ((averages_last k c W X).whiskerRight Y).postcomp a
  apply ((h₀.add h₁).add h₂).unique
  apply (h₃.add h₄).congr
  intro Z
  simpa [a] using! (c.closed_faces hc W X Y Z).symm

/-- A closed conventional three-cochain is the boundary of the negative
of its last-variable average, `d₂(-b) = c`. -/
theorem d₂_neg_averageLast (hc : d₃ C k c = 0) :
    d₂ (𝟭 C) k (-(averageLast k c)) = c := by
  rw [map_neg]
  ext W X Y
  change -(AssociatorCochain.atTriple (d₂ (𝟭 C) k (averageLast k c)) W X Y) =
    c.atTriple W X Y
  rw [d₂_identity,Preadditive.comp_add,Preadditive.add_comp]
  have h := average_closed_faces k c hc W X Y
  dsimp only at h
  rw [add_assoc] at h
  rw [eq_sub_iff_add_eq.mpr h]
  abel

end AssociatorCochain

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category* C] [FusionCategory k C] [HasSplitCentralUnit k C]

/-- A linear choice of primitive `Z³ → C²` for all third cocycles. -/
def threeCocyclePrimitive : ThreeCocycles C k →ₗ[k] TwoCochain (𝟭 C) :=
  -((AssociatorCochain.averageLastLinear k).comp (ThreeCocycles C k).subtype)

/-- The primitive splits the differential on the subspace of cocycles. -/
@[simp] theorem d₂_threeCocyclePrimitive (z : ThreeCocycles C k) :
    d₂ (𝟭 C) k (threeCocyclePrimitive k z) = z.val :=
  AssociatorCochain.d₂_neg_averageLast k z.val z.property

/-- The conventional three-cochain complex is exact at `C³`. -/
theorem range_d₂_eq_ker_d₃ :
    LinearMap.range (d₂ (𝟭 C) k) = LinearMap.ker (d₃ C k) := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact d₃_d₂ C k b
  · intro hc
    exact ⟨_,AssociatorCochain.d₂_neg_averageLast k c hc⟩

/-- Ocneanu rigidity in degree three, `H³_DY(C) = 0` for any fusion category
with split central induction unit, including in positive characteristic. -/
theorem subsingleton_H3 (C : Type*) [Category* C] [FusionCategory k C] [HasSplitCentralUnit k C] :
    Subsingleton (H3 C k) := by
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (threeBoundaries C k) x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (threeBoundaries C k) y
  apply (classOf₃_eq_iff C k v w).mpr
  rw [← LinearMap.mem_range,range_d₂_eq_ker_d₃]
  exact (v - w).property

include k in
/-- Any two first-order deformations of the associator are related by a
natural tensorator of the form `𝟙 + εt` over the dual numbers. -/
theorem AssociatorDeformation.rigidity (x y : AssociatorDeformation C) : x.Gauge y := by
  let := subsingleton_H3 k C
  exact AssociatorDeformation.rigidity_of_subsingleton_H3 k x y

include k in
/-- Every formal deformation of the associator on the fixed tensor bifunctor
is gauge-equivalent to the original one over `C⟦t⟧`, by a single gauge. -/
theorem FormalAssociator.rigidity (x : FormalAssociator C) :
    Nonempty (FormalAssociator.Gauge x (FormalAssociator.trivial C)) := by
  let := subsingleton_H3 k C
  exact FormalAssociator.rigidity_of_subsingleton_H3 k x

end CatLib.DavydovYetter
