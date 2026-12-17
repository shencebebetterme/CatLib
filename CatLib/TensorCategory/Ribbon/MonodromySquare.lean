/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:47:36 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.GeneratorResolution
public import CatLib.TensorCategory.Braided.Twist
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure

/-! # A monodromy obstruction to a summand

Suppose Y is a retract of its square. If the first monodromy acts by
the same scalar on maps from U to X ⊗ Y and to (X ⊗ Y) ⊗ Y, then that
scalar must be one or the former Hom space vanishes. Indeed, sliding
X around both Y strands squares the scalar, but naturality identifies
the action on the included copy of Y with the original monodromy.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The pure braid identity obtained by moving one strand around two
consecutive strands, with a final crossing of the two latter strands. -/
theorem doubleBraiding_square_braid (X Y : C) :
    let L := (α_ X Y Y).inv ≫ (doubleBraiding X Y).hom ▷ Y ≫ (α_ X Y Y).hom
    (doubleBraiding X (Y ⊗ Y)).hom ≫ X ◁ (β_ Y Y).hom =
      L ≫ X ◁ (β_ Y Y).hom ≫ L := by
  dsimp only [doubleBraiding,Iso.trans_hom]
  rw [braiding_tensor_right_hom,braiding_tensor_left_hom,comp_whiskerRight]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← yang_baxter Y Y X,← yang_baxter_assoc Y X Y]
  simp only [Iso.hom_inv_id_assoc]

variable {K : Type*} [Field K] [Preadditive C] [Linear K C] {X Y U : C} {c : K}

theorem monodromy_square_scalar
    (h : ∀ g : U ⟶ (X ⊗ Y) ⊗ Y, g ≫ (doubleBraiding X Y).hom ▷ Y = c • g)
    (g : U ⟶ X ⊗ (Y ⊗ Y)) :
    g ≫ (doubleBraiding X (Y ⊗ Y)).hom = (c*c) • g := by
  let L := (α_ X Y Y).inv ≫ (doubleBraiding X Y).hom ▷ Y ≫ (α_ X Y Y).hom
  let B := X ◁ (β_ Y Y).hom
  have l (g : U ⟶ X ⊗ (Y ⊗ Y)) : g ≫ L = c • g := by
    dsimp only [L]
    rw [← Category.assoc,← Category.assoc,h,Linear.smul_comp,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have eq := congrArg (fun t => g ≫ t) (doubleBraiding_square_braid X Y)
  change g ≫ (doubleBraiding X (Y ⊗ Y)).hom ≫ B = g ≫ L ≫ B ≫ L at eq
  rw [← Category.assoc,← Category.assoc g L,l,Linear.smul_comp,
    ← Category.assoc,l,smul_smul,← Linear.smul_comp] at eq
  exact (cancel_mono B).mp eq

theorem zero_of_monodromy_square (r : Retract Y (Y ⊗ Y))
    (hc : c ≠ 0) (hne : c ≠ 1)
    (h : ∀ g : U ⟶ (X ⊗ Y) ⊗ Y, g ≫ (doubleBraiding X Y).hom ▷ Y = c • g)
    (f : U ⟶ X ⊗ Y) (hf : f ≫ (doubleBraiding X Y).hom = c • f) : f = 0 := by
  let g := f ≫ X ◁ r.i
  have u : g ≫ (doubleBraiding X (Y ⊗ Y)).hom = c • g := by
    dsimp only [g]
    rw [Category.assoc,← doubleBraiding_naturality_right,← Category.assoc,hf,Linear.smul_comp]
  have e : (c - c*c) • g = 0 := by
    rw [sub_smul,← u,monodromy_square_scalar h,sub_self]
  have ne : c - c*c ≠ 0 := sub_ne_zero.mpr fun eq =>
    hne (mul_left_cancel₀ hc (eq.symm.trans (mul_one c).symm))
  have z : g = 0 := (smul_eq_zero.mp e).resolve_left ne
  have w := congrArg (fun p => p ≫ X ◁ r.r) z
  simpa only [g,Category.assoc,← whiskerLeft_comp,r.retract,whiskerLeft_id,Category.comp_id,
    Limits.zero_comp] using w

variable [MonoidalPreadditive C] [MonoidalLinear K C]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem scalar_on_resolution {I : Type*} {W : I → C} {A : C}
    (d : Resolves W A) (F : C ⥤ C) [F.Additive] [F.Linear K] (m : A ⟶ A)
    (h : ∀ i, (∀ p : W i ⟶ A, p ≫ m = c • p) ∨ (∀ f : U ⟶ F.obj (W i), f = 0))
    (g : U ⟶ F.obj A) : g ≫ F.map m = c • g := by
  obtain ⟨n,a,p,q,eq⟩ := d
  have w : ∑ j, (g ≫ F.map (p j)) ≫ F.map (q j) = g := by
    simp only [Category.assoc,← F.map_comp,← Preadditive.comp_sum,← F.map_sum,
      eq,F.map_id,Category.comp_id]
  rw [← w,Preadditive.sum_comp,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases h (a j) with v|v
  · rw [Category.assoc,← F.map_comp,v,F.map_smul,Linear.comp_smul]
  · rw [v (g ≫ F.map (p j)),Limits.zero_comp,Limits.zero_comp,smul_zero]

private theorem twist_scalar (t : BraidingTwist C) {x y : K} (nx : x ≠ 0)
    (tx : t.θ.hom.app X = x • 𝟙 X) (ty : t.θ.hom.app Y = y • 𝟙 Y)
    (tu : t.θ.hom.app U = x • 𝟙 U) (p : U ⟶ X ⊗ Y) :
    y • (p ≫ (doubleBraiding X Y).hom) = p := by
  have e := t.θ.hom.naturality p
  change p ≫ t.θ.hom.app (X ⊗ Y) = t.θ.hom.app U ≫ p at e
  have w : t.θ.hom.app (X ⊗ Y) = (x*y) • (doubleBraiding X Y).hom := by
    rw [t.tensor,tx,ty,MonoidalCategory.tensorHom_def]
    simp [smul_smul,mul_comm]
  erw [w,tu,Linear.comp_smul,Linear.smul_comp,Category.id_comp,mul_smul] at e
  exact (smul_right_inj nx).mp e

/-- An alternative to the occurrence of Y in its square. If X occurs
in X ⊗ Y, then every copy of U in X ⊗ Y also occurs in X ⊗ (Y ⊗ Y).
Balancing forces the square of the twist of Y to occur there. -/
private theorem zero_of_missing_square (t : BraidingTwist C)
    {x y : K} (nx : x ≠ 0) (ny : y ≠ 0)
    (tx : t.θ.hom.app X = x • 𝟙 X) (tu : t.θ.hom.app U = x • 𝟙 U)
    (h : ∀ g : U ⟶ (X ⊗ Y) ⊗ Y, g ≫ (doubleBraiding X Y).hom ▷ Y = y⁻¹ • g)
    {J : Type*} {V : J → C} (d : Resolves V (Y ⊗ Y))
    (hv : ∀ j, ∃ z : K, z ≠ y*y ∧ t.θ.hom.app (V j) = z • 𝟙 (V j))
    (g : U ⟶ X ⊗ (Y ⊗ Y)) : g = 0 := by
  have v (j : J) (p : U ⟶ X ⊗ V j) (q : V j ⟶ Y ⊗ Y) : p ≫ X ◁ q = 0 := by
    obtain ⟨z,nz,tz⟩ := hv j
    have e : z • ((p ≫ X ◁ q) ≫ (doubleBraiding X (Y ⊗ Y)).hom) = p ≫ X ◁ q := by
      rw [Category.assoc,← doubleBraiding_naturality_right,← Category.assoc,
        ← Linear.smul_comp,twist_scalar t nx tx tz tu]
    rw [monodromy_square_scalar h,smul_smul,← mul_inv,← div_eq_mul_inv] at e
    have ne : z / (y*y) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun eq => nz ((div_eq_one_iff_eq (mul_ne_zero ny ny)).mp eq)
    have eq : (z / (y*y) - 1) • (p ≫ X ◁ q) = 0 := by rw [sub_smul,e,one_smul,sub_self]
    exact (smul_eq_zero.mp eq).resolve_left ne
  obtain ⟨n,a,p,q,eq⟩ := d
  let F := tensorLeft X
  have e : ∑ j, (g ≫ F.map (p j)) ≫ F.map (q j) = g := by
    simp only [Category.assoc,← F.map_comp,← Preadditive.comp_sum,← F.map_sum,
      eq,F.map_id]
    exact Category.comp_id _
  exact e.symm.trans (Finset.sum_eq_zero fun j _ => v (a j) _ (q j))

/-- Twist test for excluding an object U by a tensor square. The objects in a
resolution that can receive maps from U after appending Y must have the
twist of X. The first case uses Y as a summand of its square. The second
uses a restriction on the twists of all summands of that square. -/
theorem BraidingTwist.zero_of_square (t : BraidingTwist C) {I : Type*} {W : I → C}
    (d : Resolves W (X ⊗ Y))
    {x y : K} (nx : x ≠ 0) (ny : y ≠ 0) (hy : y ≠ 1)
    (tx : t.θ.hom.app X = x • 𝟙 X) (ty : t.θ.hom.app Y = y • 𝟙 Y)
    (tu : t.θ.hom.app U = x • 𝟙 U)
    (h : ∀ i, t.θ.hom.app (W i) = x • 𝟙 (W i) ∨ ∀ f : U ⟶ W i ⊗ Y, f = 0)
    (r : Nonempty (Retract Y (Y ⊗ Y)) ∨ (Nonempty (Retract X (X ⊗ Y)) ∧
      ∃ J : Type*, ∃ V : J → C, Resolves V (Y ⊗ Y) ∧
        ∀ j, ∃ z : K, z ≠ y*y ∧ t.θ.hom.app (V j) = z • 𝟙 (V j)))
    (f : U ⟶ X ⊗ Y) : f = 0 := by
  have m (i) : (∀ p : W i ⟶ X ⊗ Y, p ≫ (doubleBraiding X Y).hom = y⁻¹ • p) ∨
      ∀ f : U ⟶ W i ⊗ Y, f = 0 := by
    apply (h i).imp_left
    intro hi p
    exact (inv_smul_smul₀ ny _).symm.trans (congrArg (y⁻¹ • ·) (twist_scalar t nx tx ty hi p))
  have w : ∀ g : U ⟶ (X ⊗ Y) ⊗ Y, g ≫ (doubleBraiding X Y).hom ▷ Y = y⁻¹ • g :=
    scalar_on_resolution d (tensorRight Y) _ m
  rcases r with rc|rs
  · obtain ⟨r'⟩ := rc
    exact zero_of_monodromy_square r' (inv_ne_zero ny) (inv_ne_one.mpr hy) w f
      ((inv_smul_smul₀ ny _).symm.trans (congrArg (y⁻¹ • ·) (twist_scalar t nx tx ty tu f)))
  obtain ⟨⟨r⟩,J,V,d',v⟩ := rs
  have q := zero_of_missing_square t nx ny tx tu w d' v
    ((f ≫ r.i ▷ Y) ≫ (α_ X Y Y).hom)
  have e := congrArg (fun p => p ≫ (α_ X Y Y).inv ≫ r.r ▷ Y) q
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,r.retract,
    id_whiskerRight,Category.comp_id,Limits.zero_comp] using e

end CatLib
