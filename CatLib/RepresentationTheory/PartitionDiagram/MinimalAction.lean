/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:47:40 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Classification
public import CatLib.RepresentationTheory.PartitionDiagram.SimpleImages
public import CatLib.RepresentationTheory.SpechtColors

/-! # The action of the symbol at first occurrence

On a simple summand that is absent from shorter rows, every endomorphism
has the same action as its permutation part. Under integer specialization
the latter acts by permuting positions in a coloring.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
open scoped MonoidAlgebra Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (k : Type) [Field k] (n : ℕ)

instance specializeLinear : (specialize k n).Linear k where
  map_smul {X Y} f c := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change Diagrams k X Y at f
    change (evaluate k n (c • f)).vecMulLinear = c • (evaluate k n f).vecMulLinear
    rw [map_smul]
    exact LinearMap.ext fun v => Matrix.vecMul_smul v c (evaluate k n f)

instance interpolateLinear : (interpolate k n).Linear k := by
  unfold interpolate
  infer_instance

theorem interpolateRow_natural {X Y : Row (n:k)} (f : X ⟶ Y) :
    (interpolate k n).map ((rows (n:k)).map f) ≫ (interpolateRow k n Y).hom =
    (interpolateRow k n X).hom ≫ (specialize k n).map f := by
  let := representationsSplit k n
  exact (AdditiveEnvelope.completeIso (specialize k n)).hom.naturality f

local notation "G" => Equiv.Perm (Fin n)
local notation "I" => interpolate k n
local notation "R" => rows (n:k)

theorem symbol_on_first_row {W : FDRep k (G)} {X : Row (n:k)}
    (h : ∀ Y : Row (n:k), Fintype.card Y < Fintype.card X →
      ∀ a : W ⟶ (I).obj ((R).obj Y), a = 0)
    (a : W ⟶ (I).obj ((R).obj X)) (f : (R).obj X ⟶ (R).obj X) :
    a ≫ (I).map f = a ≫ (I).map (permMap X (symbol X f)) := by
  obtain ⟨g,rfl⟩ := (R).map_surjective f
  induction g using hom_induction with
  | zero => rw [Functor.map_zero, map_zero, map_zero]
  | add x y ex ey => simp only [Functor.map_add, map_add, Preadditive.comp_add, ex, ey]
  | smul c x e => simp only [Functor.map_smul, map_smul, Linear.comp_smul, e]
  | basis P =>
    rcases factor_diagram (X := X) P with ⟨s,rfl⟩ | ⟨Y,b,c,lt,e⟩
    · change a ≫ (I).map ((R).map (relabel s)) =
        a ≫ (I).map (permMap X (symbol X ((R).map (relabel s))))
      rw [symbol_map, topPart_relabel, permMap_of]
    · rw [e, Functor.map_comp, symbol_short lt, Functor.map_comp, ← Category.assoc,
        h Y lt (a ≫ (I).map ((R).map b)), zero_comp, map_zero, Functor.map_zero, comp_zero]

variable (r : ℕ)

local notation "Xr" => standard (n:k) r
local notation "er" => interpolateRow k n (Xr)

/-- The algebra on the top row acts by precomposition on colorings. -/
theorem interpolate_places (a : k[Equiv.Perm (Fin r)])
    (v : (I).obj ((R).obj (Xr))) :
    (((I).map (permMap (Xr) a) ≫ (er).hom).hom.hom.hom v) =
      Specht.places k n r a ((er).hom.hom.hom.hom v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, Functor.map_zero, zero_comp, map_zero]
    rfl
  | add a b ha hb =>
    rw [map_add, Functor.map_add, Preadditive.add_comp, map_add, LinearMap.add_apply, ← ha, ← hb]
    rfl
  | single σ c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul,
      Functor.map_smul, Linear.smul_comp]
    erw [permMap_of (Xr) σ, interpolateRow_natural,
      map_smul, LinearMap.smul_apply]
    change c • ((specialize k n).map (relabel (X := Xr) (Y := Xr) σ)).hom.hom.hom
      ((er).hom.hom.hom.hom v) = _
    congr 1
    funext y
    exact (relabel_apply k n (A := Xr) (B := Xr) σ _ y).trans
      (Specht.places_apply σ _ y).symm

end CatLib.PartitionDiagram
