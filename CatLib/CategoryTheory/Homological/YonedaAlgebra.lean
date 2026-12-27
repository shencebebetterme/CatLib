/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Category.Ring.Basic

/-! # Yoneda algebras and their maps under exact functors

The product has the order of multiplication in the endomorphism ring.
Instances for the graded operations stay local to this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DirectSum

universe w w' v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C)

/-- The Yoneda product: `f * g` is `g` followed by `f`, as for endomorphisms. -/
@[instance_reducible]
def extGMul : GradedMonoid.GMul fun n : ℕ => Ext X X n where
  mul {i j} f g := g.comp f (add_comm j i)

/-- The graded unit is the class of the identity. -/
@[instance_reducible]
def extGOne : GradedMonoid.GOne fun n : ℕ => Ext X X n where
  one := Ext.mk₀ (𝟙 X)

attribute [local instance] extGMul extGOne

variable {X} in
/-- A composite of classes does not depend on the name of its degree. -/
private theorem mk_comp_congr {a b c c' : ℕ} (α : Ext X X a) (β : Ext X X b) (h : a + b = c)
    (h' : a + b = c') :
    GradedMonoid.mk (A := fun n : ℕ => Ext X X n) c (α.comp β h) =
      GradedMonoid.mk c' (α.comp β h') := by
  subst h
  subst h'
  rfl

@[instance_reducible]
def extGRing : GRing fun n : ℕ => Ext X X n where
  mul_zero {i j} f := show (0 : Ext X X j).comp f (add_comm j i) = 0 by simp
  zero_mul {i j} g := show g.comp (0 : Ext X X i) (add_comm j i) = 0 by simp
  mul_add f g g' := Ext.add_comp _ _ _ _
  add_mul f f' g := Ext.comp_add _ _ _ _
  one_mul := fun ⟨n, f⟩ => by
    show GradedMonoid.mk (0 + n) (f.comp (Ext.mk₀ (𝟙 X)) _) = _
    rw [mk_comp_congr f (Ext.mk₀ (𝟙 X)) (c' := n) _ (add_zero n), Ext.comp_mk₀_id]
    rfl
  mul_one := fun ⟨n, f⟩ => by
    show GradedMonoid.mk (n + 0) ((Ext.mk₀ (𝟙 X)).comp f _) = _
    rw [mk_comp_congr (Ext.mk₀ (𝟙 X)) f (c' := n) _ (zero_add n), Ext.mk₀_id_comp]
    rfl
  mul_assoc := fun ⟨i, f⟩ ⟨j, g⟩ ⟨l, h⟩ => by
    show GradedMonoid.mk (i + j + l) (h.comp (g.comp f (add_comm j i)) (add_comm l (i + j))) =
      GradedMonoid.mk (i + (j + l))
        ((h.comp g (add_comm l j)).comp f (add_comm (j + l) i))
    rw [← Ext.comp_assoc h g f (show l + j = j + l by omega) (show j + i = i + j by omega)
      (show l + j + i = i + j + l by omega)]
    exact mk_comp_congr _ _ _ _
  natCast n := n • Ext.mk₀ (𝟙 X)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • Ext.mk₀ (𝟙 X)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

attribute [local instance] extGRing

/-- The graded endomorphism algebra of an object in an abelian category. -/
def YonedaAlgebra : RingCat.{w} :=
  letI := extGRing X
  RingCat.of (⨁ n : ℕ, Ext X X n)

namespace YonedaAlgebra
variable {X}

/-- Include an extension class in the Yoneda algebra. -/
def of (n : ℕ) : Ext X X n →+ YonedaAlgebra X := DirectSum.of (fun m => Ext X X m) n

theorem of_mul_of {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    of i f * of j g = of (i + j) (g.comp f (add_comm j i)) :=
  DirectSum.of_mul_of f g

theorem one_def : (1 : YonedaAlgebra X) = of 0 (Ext.mk₀ (𝟙 X)) := rfl

@[elab_as_elim]
theorem induction_on {P : YonedaAlgebra X → Prop} (x : YonedaAlgebra X) (zero : P 0)
    (of' : ∀ (n : ℕ) (f : Ext X X n), P (of n f)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on x zero of' add

variable (X) (k : Type*) [CommRing k] [Linear k C]

@[instance_reducible]
def extGAlgebra : GAlgebra k (fun n : ℕ => Ext X X n) where
  toFun :=
    { toFun := fun r => r • Ext.mk₀ (𝟙 X)
      map_zero' := zero_smul k _
      map_add' := fun r s => add_smul r s _ }
  map_one := one_smul k _
  map_mul r s := by
    change GradedMonoid.mk 0 ((r * s) • Ext.mk₀ (𝟙 X)) = GradedMonoid.mk 0
      ((s • Ext.mk₀ (𝟙 X)).comp (r • Ext.mk₀ (𝟙 X)) (add_comm 0 0))
    rw [Ext.comp_smul, Ext.smul_comp, Ext.comp_mk₀_id, mul_smul]
  commutes r := fun ⟨n,f⟩ => by
    change GradedMonoid.mk (A := fun n : ℕ => Ext X X n) (0+n) (f.comp (r • Ext.mk₀ (𝟙 X)) (add_comm n 0)) =
      GradedMonoid.mk (n+0) ((r • Ext.mk₀ (𝟙 X)).comp f (add_comm 0 n))
    rw [mk_comp_congr f (r • Ext.mk₀ (𝟙 X)) (c' := n) _ (add_zero n), Ext.comp_smul, Ext.comp_mk₀_id, Ext.smul_comp,
      Ext.mk₀_id_comp]
    rfl
  smul_def r := fun ⟨n,f⟩ => by
    change GradedMonoid.mk (A := fun n : ℕ => Ext X X n) n (r • f) =
      GradedMonoid.mk (A := fun n : ℕ => Ext X X n) (0+n) (f.comp (r • Ext.mk₀ (𝟙 X)) (add_comm n 0))
    rw [mk_comp_congr f (r • Ext.mk₀ (𝟙 X)) (c' := n) _ (add_zero n), Ext.comp_smul, Ext.comp_mk₀_id]

attribute [local instance] extGAlgebra

set_option backward.inferInstanceAs.wrap false in
instance : Algebra k (YonedaAlgebra X) :=
  inferInstanceAs (Algebra k (⨁ n : ℕ, Ext X X n))

variable {k X} in
theorem of_smul (r : k) {n : ℕ} (a : Ext X X n) : of n (r • a) = r • of n a :=
  map_smul (DirectSum.lof k ℕ (fun m => Ext X X m) n) r a

section Functor

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [Linear k D]
  {X} {Y : D} (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (e : F.obj X ≅ Y)

/-- The map `Ext^n(X, X) → Ext^n(Y, Y)`: apply the functor and transport along the isomorphism. -/
def mapComponent (n : ℕ) : Ext X X n →ₗ[k] Ext Y Y n :=
  (Ext.bilinearCompOfLinear k Y (F.obj X) Y 0 n n (zero_add n) (Ext.mk₀ e.inv)).comp
    ((Ext.postcompOfLinear (Ext.mk₀ e.hom) k (F.obj X) (add_zero n)).comp
      (F.mapExtLinearMap k X X n))

/-- The component of `mapTo` on a class. -/
theorem mapComponent_apply (n : ℕ) (f : Ext X X n) :
    mapComponent k F e n f = (Ext.mk₀ e.inv).comp
      ((f.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n) :=
  rfl

/-- The component of `mapTo` in degree zero keeps the unit. -/
theorem lof_mapComponent_one :
    (DirectSum.lof k ℕ (fun m => Ext Y Y m) 0).comp (mapComponent k F e 0)
        (GradedMonoid.GOne.one (A := fun n : ℕ => Ext X X n)) = 1 := by
  rw [LinearMap.comp_apply, mapComponent_apply]
  show DirectSum.of (fun m => Ext Y Y m) 0 _ = _
  congr 1
  show (Ext.mk₀ e.inv).comp (((Ext.mk₀ (𝟙 X)).mapExactFunctor F).comp _ _) _ = Ext.mk₀ (𝟙 Y)
  rw [Ext.mapExactFunctor_mk₀, F.map_id, Ext.mk₀_comp_mk₀, Category.id_comp,
    Ext.mk₀_comp_mk₀, e.inv_hom_id]

/-- The components of `mapTo` are multiplicative. -/
theorem lof_mapComponent_mul {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    (DirectSum.lof k ℕ (fun m => Ext Y Y m) (i + j)).comp (mapComponent k F e (i + j))
        (GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g) =
      (DirectSum.lof k ℕ (fun m => Ext Y Y m) i).comp (mapComponent k F e i) f *
        (DirectSum.lof k ℕ (fun m => Ext Y Y m) j).comp (mapComponent k F e j) g := by
  simp only [LinearMap.comp_apply, mapComponent_apply]
  show DirectSum.of (fun m => Ext Y Y m) (i + j) _ =
    DirectSum.of (fun m => Ext Y Y m) i _ * DirectSum.of (fun m => Ext Y Y m) j _
  rw [DirectSum.of_mul_of]
  congr 1
  show _ = Ext.comp _ _ (add_comm j i)
  rw [show GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g =
    g.comp f (add_comm j i) from rfl, Ext.mapExactFunctor_comp]
  set G := g.mapExactFunctor F
  set H := f.mapExactFunctor F
  rw [Ext.comp_assoc (Ext.mk₀ e.inv) (G.comp (Ext.mk₀ e.hom) (add_zero j))
    ((Ext.mk₀ e.inv).comp (H.comp (Ext.mk₀ e.hom) (add_zero i)) (zero_add i)) (zero_add j)
    (add_comm j i) (by omega)]
  congr 1
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id,
    Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]

/-- The homomorphism of Yoneda algebras `Ext^•(X, X) → Ext^•(Y, Y)` of an exact `k`-linear
functor `F` and an isomorphism `e : F X ≅ Y`: a class of degree `n` is mapped by `F` and
transported along `e`.

-/
def mapTo : YonedaAlgebra X →ₐ[k] YonedaAlgebra Y :=
  let φ := DirectSum.toAlgebra k (fun n : ℕ => Ext X X n)
    (fun n => (DirectSum.lof k ℕ (fun m => Ext Y Y m) n).comp (mapComponent k F e n))
    (lof_mapComponent_one k F e) (fun f g => lof_mapComponent_mul k F e f g)
  { φ.toRingHom with commutes' := fun _ => φ.commutes _ }

/-- The value of `mapTo` on a class. -/
theorem mapTo_of (n : ℕ) (f : Ext X X n) :
    mapTo k F e (of n f) = of n ((Ext.mk₀ e.inv).comp
      ((f.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n)) :=
  by
    delta mapTo of
    exact DirectSum.toAddMonoid_of
      (fun m => ((DirectSum.lof k ℕ (fun l => Ext Y Y l) m).comp
        (mapComponent k F e m)).toAddMonoidHom) n f

end Functor

end YonedaAlgebra
end CatLib
