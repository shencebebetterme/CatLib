/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.DirectSum
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.SignTwist
/-
The matrix model of `ℤ/2`-graded vector spaces with the Koszul sign braiding and the category
of super vector spaces.
-/
public import CatLib.TensorCategory.SubcategoryLift
public import CatLib.Models.SuperVectorSpaces
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Models.GradedVec.Scalar.Fibre
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
/-! # Super vector spaces as `ℤ/2`-graded vector spaces in the matrix model -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u
variable {k : Type u} [Field k] [CharZero k]

namespace CatLib.SVec

/-! ### Components of morphisms of super vector spaces -/

omit [CharZero k] in
theorem comp_hom {A B C : (SVec k)} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem associator_hom_hom (A B C : (SVec k)) : (α_ A B C).hom.hom = (α_ A.V B.V C.V).hom :=
  Action.associator_hom_hom A B C

theorem leftUnitor_hom_hom (A : (SVec k)) : (λ_ A).hom.hom = (λ_ A.V).hom :=
  Action.leftUnitor_hom_hom A

theorem rightUnitor_hom_hom (A : (SVec k)) : (ρ_ A).hom.hom = (ρ_ A.V).hom :=
  Action.rightUnitor_hom_hom A

theorem whiskerRight_hom {A B : (SVec k)} (f : A ⟶ B) (C : (SVec k)) : (f ▷ C).hom = f.hom ▷ C.V :=
  rfl

theorem whiskerLeft_hom (A : (SVec k)) {B C : (SVec k)} (f : B ⟶ C) : (A ◁ f).hom = A.V ◁ f.hom :=
  rfl

/-- The braiding of two super vector spaces, as a morphism of vector spaces: the exchange of
the factors after the sign operator of the two parity involutions. -/
theorem braiding_hom_hom (A B : (SVec k)) :
    (β_ A B).hom.hom =
      ((2⁻¹ : k) • (𝟙 (A.V ⊗ B.V) + ((parity k).app A).hom ▷ B.V + A.V ◁ ((parity k).app B).hom -
        ((parity k).app A).hom ▷ B.V ≫ A.V ◁ ((parity k).app B).hom)) ≫ (β_ A.V B.V).hom := by
  change Parity.sign k ((parity k).app A).hom ((parity k).app B).hom ≫ (β_ A.V B.V).hom = _
  rw [TensorCategory.parity_sign_eq_signTwist]
  rfl

/-- The braiding of two super vector spaces on a pure tensor `x ⊗ y`, in terms of the parity
involutions `P`: it is `(y ⊗ x + y ⊗ P x + P y ⊗ x - P y ⊗ P x) / 2`. -/
theorem braiding_hom_tmul (A B : (SVec k)) (x : A.V) (y : B.V) :
    (β_ A B).hom.hom.hom.hom (x ⊗ₜ[k] y) =
      (2⁻¹ : k) • (y ⊗ₜ[k] x + y ⊗ₜ[k] ((parity k).app A).hom.hom.hom x +
        ((parity k).app B).hom.hom.hom y ⊗ₜ[k] x -
        ((parity k).app B).hom.hom.hom y ⊗ₜ[k] ((parity k).app A).hom.hom.hom x) := by
  rw [braiding_hom_hom]
  change (β_ A.V.obj B.V.obj).hom.hom ((2⁻¹ : k) • (x ⊗ₜ[k] y +
    ((parity k).app A).hom.hom.hom x ⊗ₜ[k] y + x ⊗ₜ[k] ((parity k).app B).hom.hom.hom y -
      ((parity k).app A).hom.hom.hom x ⊗ₜ[k] ((parity k).app B).hom.hom.hom y)) = _
  rw [map_smul, map_sub, map_add, map_add]
  rfl

end CatLib.SVec

namespace CatLib.TensorCategory.VecG

open groupCohomology SuperVectorSpaces

private theorem parity_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 :=
  (eq_one_or_generator.{0} ⟨a⟩).imp (congrArg ULift.down) (congrArg ULift.down)

/-! ### The Koszul sign and the action of `ℤ/2` on graded vector spaces -/

/-- Evaluating the braiding character on a fixed degree gives the corresponding
action of the parity group on homogeneous components. -/
def koszulCharacter (k : Type u) [CommRing k] (g : Multiplicative (ZMod 2)) :
    Multiplicative (ZMod 2) →* kˣ where
  toFun a := (sVecCocycle k).1.2 g a
  map_one' := by rw [sVecCocycle_braid, toAdd_one, mul_zero, zsign_zero]
  map_mul' a b := by rw [sVecCocycle_braid, sVecCocycle_braid, sVecCocycle_braid,
      toAdd_mul, mul_add, zsign_add]

theorem koszulCharacter_generator (k : Type u) [CommRing k] :
    koszulCharacter k (Multiplicative.ofAdd 1) = parityCharacter k := by
  apply MonoidHom.ext
  intro a
  change zsign k (1 * a.toAdd) = zsign k a.toAdd
  rw [one_mul]

/-- The Koszul sign is the value of the same bicharacter as the braiding. -/
abbrev koszulSign (k : Type u) [CommRing k] (a b : Multiplicative (ZMod 2)) : k :=
  (koszulCharacter k a b : k)

theorem koszulSign_one_left (k : Type u) [CommRing k] (b : Multiplicative (ZMod 2)) :
    koszulSign k 1 b = 1 := by
  change (zsign k (0 * b.toAdd) : k) = 1
  rw [zero_mul, zsign_zero, Units.val_one]

theorem koszulSign_one_right (k : Type u) [CommRing k] (a : Multiplicative (ZMod 2)) :
    koszulSign k a 1 = 1 := by rw [koszulSign, map_one, Units.val_one]

theorem koszulSign_ofAdd_one_ofAdd_one (k : Type u) [CommRing k] :
    koszulSign k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
  rw [koszulSign, koszulCharacter_generator]
  change (zsign k 1 : k) = -1
  rw [zsign_one, Units.val_neg, Units.val_one]

theorem koszulSign_mul_left (k : Type u) [CommRing k] (a b c : Multiplicative (ZMod 2)) :
    koszulSign k (a * b) c = koszulSign k a c * koszulSign k b c := by
  change (zsign k ((a.toAdd + b.toAdd) * c.toAdd) : k) = _
  rw [add_mul, zsign_add, Units.val_mul]
  rfl

theorem koszulSign_mul_right (k : Type u) [CommRing k] (a b c : Multiplicative (ZMod 2)) :
    koszulSign k a (b * c) = koszulSign k a b * koszulSign k a c :=
  congrArg Units.val (map_mul (koszulCharacter k a) b c)

theorem koszulSign_ofAdd_one_injective {a b : Multiplicative (ZMod 2)}
    (h : koszulSign k (Multiplicative.ofAdd 1) a = koszulSign k (Multiplicative.ofAdd 1) b) :
    a = b := by
  rcases parity_cases a with rfl | rfl <;> rcases parity_cases b with rfl | rfl <;>
    simp only [koszulSign_one_right, koszulSign_ofAdd_one_ofAdd_one] at h ⊢ <;>
    norm_num at h

variable {ω : associatorCocycles (Multiplicative (ZMod 2)) kˣ}

/-- The action of an element `g` of `ℤ/2` on an object of `Vec_{ℤ/2}^ω`: the basis vector `i`
is multiplied by the Koszul sign of `g` and the degree of `i`. -/
def parityHom (g : Multiplicative (ZMod 2)) (X : VecG k ω) : X ⟶ X :=
  (characterAut (koszulCharacter k g) X).hom

omit [CharZero k] in
theorem parityHom_one (X : VecG k ω) : parityHom 1 X = 𝟙 X :=
  (mono_refl_eq_id_iff X _).2 fun _ => koszulSign_one_left k _

omit [CharZero k] in
theorem parityHom_mul (g h : Multiplicative (ZMod 2)) (X : VecG k ω) :
    parityHom (g * h) X = parityHom h X ≫ parityHom g X := by
  rw [parityHom, parityHom, parityHom, characterAut, characterAut, characterAut,
    monoIso_hom, monoIso_hom, monoIso_hom, mono_comp_mono]
  exact mono_congr (fun _ => rfl) fun i =>
    (koszulSign_mul_left k g h (X.deg i)).trans (mul_comm _ _)

omit [CharZero k] in
theorem parityHom_naturality (g : Multiplicative (ZMod 2)) {X Y : VecG k ω} (f : X ⟶ Y) :
    parityHom g X ≫ f = f ≫ parityHom g Y :=
  (characterAut_hom_naturality (koszulCharacter k g) f).symm

omit [CharZero k] in
theorem parityHom_tensor (g : Multiplicative (ZMod 2)) (X Y : VecG k ω) :
    parityHom g X ⊗ₘ parityHom g Y = parityHom g (X ⊗ Y) :=
  (characterAut_hom_tensor (koszulCharacter k g) X Y).symm

omit [CharZero k] in
theorem parityHom_unit (g : Multiplicative (ZMod 2)) :
    parityHom g (𝟙_ (VecG k ω)) = 𝟙 (𝟙_ (VecG k ω)) :=
  (mono_refl_eq_id_iff _ _).2 fun _ => koszulSign_one_right k _

/-! ### The functor -/

variable (ω) in
/-- The coordinate functor of `Vec_{ℤ/2}^ω` with values in finite dimensional vector spaces:
an object goes to the space of functions on its basis vectors. -/
def toFGModuleCat : VecG k ω ⥤ FGModuleCat.{u} k :=
  (ModuleCat.isFG k).lift (toModuleCat ω) fun X => (inferInstance : Module.Finite k (X.ι → k))

/-- The action of `ℤ/2` on the coordinate space of an object of `Vec_{ℤ/2}^ω`: the generator
multiplies the coordinate of a basis vector of odd degree by `-1`. -/
def parityRep (X : VecG k ω) : Multiplicative (ZMod 2) →* End ((toFGModuleCat ω).obj X) where
  toFun g := End.of ((toFGModuleCat ω).map (parityHom g X))
  map_one' := by rw [parityHom_one, CategoryTheory.Functor.map_id]; rfl
  map_mul' g h := by rw [parityHom_mul, CategoryTheory.Functor.map_comp]; rfl

variable (ω) in
/-- The functor from `ℤ/2`-graded vector spaces, in the matrix model, to super vector spaces:
an object goes to the space of functions on its basis vectors, on which the generator of
`ℤ/2` multiplies the coordinate of a basis vector of odd degree by `-1`; a morphism goes to
the linear map of its matrix. -/
def toSVec : VecG k ω ⥤ (SVec k) where
  obj X := Action.mk ((toFGModuleCat ω).obj X) ((parityRep X).comp MulEquiv.ulift.toMonoidHom)
  map {X Y} f :=
    { hom := (toFGModuleCat ω).map f
      comm := fun g => by
        change (toFGModuleCat ω).map (parityHom g.down X) ≫ (toFGModuleCat ω).map f =
          (toFGModuleCat ω).map f ≫ (toFGModuleCat ω).map (parityHom g.down Y)
        rw [← Functor.map_comp, ← Functor.map_comp, parityHom_naturality] }
  map_id X := Action.Hom.ext ((toFGModuleCat ω).map_id X)
  map_comp f g := Action.Hom.ext ((toFGModuleCat ω).map_comp f g)

instance toSVec_additive : (toSVec ω).Additive where
  map_add {X Y} f g := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact map_add Matrix.toLinearMapRight' (mat f) (mat g)

instance toSVec_linear : (toSVec ω).Linear k where
  map_smul {X Y} f a := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact congrArg ModuleCat.Hom.hom (Functor.Linear.map_smul (F := toModuleCat ω) f a)

instance toSVec_faithful : (toSVec ω).Faithful where
  map_injective {X Y} f g h := by
    apply mat_injective
    apply Matrix.toLinearMapRight'.injective
    exact congrArg (fun φ : (toSVec ω).obj X ⟶ (toSVec ω).obj Y => φ.hom.hom.hom) h

omit [CharZero k] in
theorem mat_parityHom (g : Multiplicative (ZMod 2)) (X : VecG k ω) :
    mat (parityHom g X) = Matrix.diagonal fun i => koszulSign k g (X.deg i) := rfl

instance toSVec_full : (toSVec ω).Full where
  map_surjective {X Y} φ := by
    obtain ⟨L, hL⟩ : ∃ L : (X.ι → k) →ₗ[k] (Y.ι → k), L = φ.hom.hom.hom := ⟨_, rfl⟩
    have hcomm : L ∘ₗ Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) =
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) ∘ₗ L := by
      rw [hL]
      exact congrArg (fun ψ : (toFGModuleCat ω).obj X ⟶ (toFGModuleCat ω).obj Y => ψ.hom.hom)
        (φ.comm generator)
    have hM : PreservesDeg X.deg Y.deg (LinearMap.toMatrixRight' L) := by
      intro i j hij
      have h1 := congrArg LinearMap.toMatrixRight' hcomm
      rw [LinearMap.toMatrixRight'_comp, LinearMap.toMatrixRight'_comp] at h1
      have h2 := congrFun (congrFun h1 i) j
      simp only [LinearEquiv.apply_symm_apply, mat_parityHom,
        Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
      by_contra h0
      exact hij (koszulSign_ofAdd_one_injective (mul_right_cancel₀ h0
        (h2.trans (mul_comm _ _))))
    refine ⟨ofMat _ hM, ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact (Matrix.toLinearMapRight'.apply_symm_apply L).trans hL

/-! ### The monoidal structure -/

/-- When the cocycle is constant equal to `1`, the coordinate functor with values in finite
dimensional vector spaces is monoidal. -/
@[instance_reducible]
def toFGModuleCatMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toFGModuleCat ω).Monoidal :=
  letI := (toModuleCatCoreMonoidal hω).toMonoidal
  SubcategoryLift.monoidal (ModuleCat.isFG k) (toModuleCat ω) _

/-- The comparison of the unit objects. -/
def toSVecε (hω : ∀ a b c, ω.1 a b c = 1) : 𝟙_ (SVec k) ≅ (toSVec ω).obj (𝟙_ (VecG k ω)) :=
  letI := toFGModuleCatMonoidal hω
  Action.mkIso (M := 𝟙_ (SVec k)) (N := (toSVec ω).obj (𝟙_ (VecG k ω)))
    (Functor.Monoidal.εIso (toFGModuleCat ω)) (fun g => by
      have h1 : (toFGModuleCat ω).map (parityHom g.down (𝟙_ (VecG k ω))) = 𝟙 _ := by
        rw [parityHom_unit, CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ (Functor.Monoidal.εIso (toFGModuleCat ω)).hom =
        (Functor.Monoidal.εIso (toFGModuleCat ω)).hom ≫
          (toFGModuleCat ω).map (parityHom g.down (𝟙_ (VecG k ω)))
      rw [h1, Category.id_comp, Category.comp_id])

/-- The comparison of the tensor products. -/
def toSVecμ (hω : ∀ a b c, ω.1 a b c = 1) (X Y : VecG k ω) :
    (toSVec ω).obj X ⊗ (toSVec ω).obj Y ≅ (toSVec ω).obj (X ⊗ Y) :=
  letI := toFGModuleCatMonoidal hω
  Action.mkIso (M := (toSVec ω).obj X ⊗ (toSVec ω).obj Y) (N := (toSVec ω).obj (X ⊗ Y))
    (Functor.Monoidal.μIso (toFGModuleCat ω) X Y) (fun g => by
      change ((toFGModuleCat ω).map (parityHom g.down X) ⊗ₘ (toFGModuleCat ω).map (parityHom g.down Y)) ≫
          Functor.LaxMonoidal.μ (toFGModuleCat ω) X Y =
        Functor.LaxMonoidal.μ (toFGModuleCat ω) X Y ≫
          (toFGModuleCat ω).map (parityHom g.down (X ⊗ Y))
      rw [← parityHom_tensor]
      exact Functor.LaxMonoidal.μ_natural (toFGModuleCat ω) (parityHom g.down X) (parityHom g.down Y))

/-- When the cocycle is constant equal to `1`, the functor to super vector spaces is
monoidal: the comparison isomorphisms are those of the coordinate functor, which commute with
the actions of `ℤ/2`. -/
def toSVecCoreMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toSVec ω).CoreMonoidal :=
  letI := toFGModuleCatMonoidal hω
  { εIso := toSVecε hω
    μIso := toSVecμ hω
    μIso_hom_natural_left := fun f X' =>
      Action.Hom.ext (Functor.LaxMonoidal.μ_natural_left (toFGModuleCat ω) f X')
    μIso_hom_natural_right := fun X' f =>
      Action.Hom.ext (Functor.LaxMonoidal.μ_natural_right (toFGModuleCat ω) X' f)
    associativity := fun X Y Z => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.comp_hom, SVec.comp_hom, SVec.associator_hom_hom,
        SVec.whiskerRight_hom, SVec.whiskerLeft_hom]
      exact Functor.LaxMonoidal.associativity (toFGModuleCat ω) X Y Z
    left_unitality := fun X => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.leftUnitor_hom_hom, SVec.whiskerRight_hom]
      exact Functor.LaxMonoidal.left_unitality (toFGModuleCat ω) X
    right_unitality := fun X => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.rightUnitor_hom_hom, SVec.whiskerLeft_hom]
      exact Functor.LaxMonoidal.right_unitality (toFGModuleCat ω) X }

/-- When the cocycle is constant equal to `1`, the functor to super vector spaces is
monoidal. -/
@[instance_reducible]
def toSVecMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toSVec ω).Monoidal :=
  (toSVecCoreMonoidal hω).toMonoidal

/-! ### The braiding -/

omit [CharZero k] in
/-- The action of an element of `ℤ/2` multiplies the coordinate of a basis vector by the
Koszul sign of its degree. -/
theorem toLinearMapRight'_parityHom_apply (g : Multiplicative (ZMod 2)) (X : VecG k ω)
    (x : X.ι → k) (i : X.ι) :
    Matrix.toLinearMapRight' (mat (parityHom g X)) x i = x i * koszulSign k g (X.deg i) :=
  toLinearMapRight'_monomial_apply (Equiv.refl X.ι) _ x i

/-- For an abelian 3-cocycle `(ω, c)` on `ℤ/2` with `ω` constant equal to `1` and `c` the
Koszul sign, the functor to super vector spaces is braided. -/
@[instance_reducible]
def toSVecBraided (ζ : AbelianThreeCocycle.cocycles (Multiplicative (ZMod 2)) kˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : k) = koszulSign k a b) :
    (toSVec (AbelianThreeCocycle.associator ζ)).Braided :=
  letI := toSVecMonoidal (ω := AbelianThreeCocycle.associator ζ) hω
  { braided := fun X Y => by
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      apply TensorProduct.ext'
      intro (x : X.ι → k) (y : Y.ι → k)
      funext (q : Y.ι × X.ι)
      change Matrix.toLinearMapRight' (mat (β_ X Y).hom) (piTensorEquiv X.ι Y.ι (x ⊗ₜ[k] y)) q =
        piTensorEquiv Y.ι X.ι
          ((β_ ((toSVec (AbelianThreeCocycle.associator ζ)).obj X)
            ((toSVec (AbelianThreeCocycle.associator ζ)).obj Y)).hom.hom.hom.hom (x ⊗ₜ[k] y)) q
      refine (toLinearMapRight'_monomial_apply (Equiv.prodComm X.ι Y.ι)
        (fun p => (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k)) _ q).trans ?_
      obtain ⟨j, i⟩ := q
      refine Eq.trans ?_ (congrArg (fun t => piTensorEquiv Y.ι X.ι t (j, i))
        (SVec.braiding_hom_tmul ((toSVec (AbelianThreeCocycle.associator ζ)).obj X)
          ((toSVec (AbelianThreeCocycle.associator ζ)).obj Y) x y).symm)
      change _ = piTensorEquiv Y.ι X.ι ((2⁻¹ : k) • (y ⊗ₜ[k] x +
        y ⊗ₜ[k] Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) x +
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) y ⊗ₜ[k] x -
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) y ⊗ₜ[k]
          Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) x)) (j, i)
      rw [map_smul, map_sub, map_add, map_add]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, piTensorEquiv_tmul,
        toLinearMapRight'_parityHom_apply, hc, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, smul_eq_mul]
      rcases parity_cases (X.deg i) with hi | hi <;>
        rcases parity_cases (Y.deg j) with hj | hj <;>
        simp only [hi, hj, koszulSign_one_left, koszulSign_one_right,
          koszulSign_ofAdd_one_ofAdd_one] <;>
        ring }

/-! ### Essential surjectivity -/

/-- An involution of a finite dimensional vector space over a field of characteristic zero has a basis of eigenvectors,
for the eigenvalue `1` and for the eigenvalue `-1`. -/
theorem exists_basis_of_involution {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (P : W →ₗ[k] W) (hP : ∀ w, P (P w) = w) :
    ∃ (n m : ℕ) (B : Module.Basis (Fin n ⊕ Fin m) k W),
      (∀ i, P (B (Sum.inl i)) = B (Sum.inl i)) ∧ ∀ j, P (B (Sum.inr j)) = -B (Sum.inr j) := by
  set Q : W →ₗ[k] W := (2⁻¹ : k) • (LinearMap.id + P) with hQ
  have hQQ : IsIdempotentElem Q := by
    apply LinearMap.ext
    intro w
    simp only [hQ, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hP]
    module
  have hc : IsCompl (LinearMap.range Q) (LinearMap.ker Q) :=
    LinearMap.IsIdempotentElem.isCompl hQQ
  have h1 : ∀ w ∈ LinearMap.range Q, P w = w := by
    rintro w ⟨u, rfl⟩
    simp only [hQ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add, hP]
    module
  have h2 : ∀ w ∈ LinearMap.ker Q, P w = -w := by
    intro w hw
    have h0 : (2⁻¹ : k) • (w + P w) = 0 := hw
    have h3 : w + P w = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
    exact eq_neg_of_add_eq_zero_right h3
  let b₁ := Module.finBasis k (LinearMap.range Q)
  let b₂ := Module.finBasis k (LinearMap.ker Q)
  refine ⟨_, _, (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl _ _ hc), fun i => ?_, fun j => ?_⟩
  · rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    exact h1 _ (b₁ i).2
  · rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    exact h2 _ (b₂ j).2

instance toSVec_essSurj : (toSVec ω).EssSurj where
  mem_essImage V := by
    obtain ⟨n, m, B, hB₁, hB₂⟩ := exists_basis_of_involution (W := V.V)
      ((SVec.parity k).app V).hom.hom.hom (fun w =>
        congrArg (fun f : V ⟶ V => f.hom.hom.hom w) ((SVec.parity k).square V))
    let X : VecG k ω := Obj.of k ω (Fin n ⊕ Fin m)
      (Sum.elim (fun _ => 1) (fun _ => Multiplicative.ofAdd 1))
    refine ⟨X, ⟨Action.mkIso (M := (toSVec ω).obj X) (N := V)
      ((ModuleCat.isFG k).isoMk B.equivFun.symm.toModuleIso) (fun g => ?_)⟩⟩
    rcases SuperVectorSpaces.eq_one_or_generator g with rfl | rfl
    · rw [map_one, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro (c : Fin n ⊕ Fin m → k)
      change B.equivFun.symm
          (Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) c) =
        ((SVec.parity k).app V).hom.hom.hom (B.equivFun.symm c)
      rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, toLinearMapRight'_parityHom_apply]
      rcases i with i | j
      · rw [hB₁]
        change (c (Sum.inl i) * koszulSign k (Multiplicative.ofAdd 1) 1) • _ = _
        rw [koszulSign_one_right, mul_one]
      · rw [hB₂]
        change (c (Sum.inr j) * koszulSign k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) • _
          = _
        rw [koszulSign_ofAdd_one_ofAdd_one, mul_neg, mul_one, neg_smul, smul_neg]

/-- The functor to super vector spaces is an equivalence of categories. -/
instance toSVec_isEquivalence : (toSVec ω).IsEquivalence where

/-- For an abelian 3-cocycle `(ω, c)` on `ℤ/2` with `ω` constant equal to `1` and `c` the
Koszul sign (`c(a, b) = -1` when `a` and `b` are both the generator, and `1` otherwise), the
braided category `Vec_{ℤ/2}^{(ω, c)}` of graded vector spaces in the matrix model is braided
equivalent to the category of super vector spaces. -/
theorem isBraidedEquivalent_sVec_of_koszulSign
    (ζ : AbelianThreeCocycle.cocycles (Multiplicative (ZMod 2)) kˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : k) = koszulSign k a b) :
    IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ)) (SVec k) :=
  letI := toSVecBraided ζ hω hc
  ⟨toSVec (AbelianThreeCocycle.associator ζ), inferInstance,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

/-! ### The model of super vector spaces -/

/-- **The two models of super vector spaces are braided equivalent.** The braided category
`Vec_{ℤ/2}^{(1, c)}` of `ℤ/2`-graded vector spaces in the matrix model, with trivial associator
and braiding `c(a, b) = (-1)^(a b)`, is braided equivalent to the category `SVec` of super
vector spaces, by the functor `CatLib.TensorCategory.VecG.toSVec`. -/
theorem isBraidedEquivalent_sVec :
    IsBraidedEquivalent k (superVec k) (SVec k) :=
  isBraidedEquivalent_sVec_of_koszulSign (sVecCocycle k) (fun _ _ _ => rfl)
    (fun _ _ => rfl)


/-- The coordinate functor as a braided equivalence, with its actual action on objects. -/
def sVecEquivalence (k : Type u) [Field k] [CharZero k] : LinearBraidedEquivalence k
    (superVec k) (SVec k) := by
  letI := toSVecBraided (sVecCocycle k) (fun _ _ _ => rfl) (fun _ _ => rfl)
  let F := toSVec (AbelianThreeCocycle.associator (sVecCocycle k))
  exact {
    equiv := F.asEquivalence
    braided := inferInstanceAs F.Braided
    additive := inferInstanceAs F.Additive
    linear := inferInstanceAs (F.Linear k) }

/-- The same parity involution is used by the fibre functor and by the
action of the generator on the representation model. -/
theorem sVecEquivalence_parity (X : superVec k) :
    (sVecEquivalence k).equiv.functor.map ((parityMap k).app X) =
      (SVec.parity k).app ((sVecEquivalence k).equiv.functor.obj X) := by
  apply Action.Hom.ext
  change (toFGModuleCat _).map ((parityMap k).app X) =
    (toFGModuleCat _).map (parityHom (Multiplicative.ofAdd 1) X)
  rw [parityHom, koszulCharacter_generator]
  rfl

/-- The coordinate equivalence preserves the marked odd line. -/
def sVecOddIso (k : Type u) [Field k] [CharZero k] :
    (sVecEquivalence k).equiv.functor.obj (fermionLine k) ≅ SVec.oddLine k := by
  let F := (sVecEquivalence k).equiv.functor
  refine Action.mkIso (M := F.obj (fermionLine k)) (N := SVec.oddLine k)
    ((ModuleCat.isFG k).isoMk (LinearEquiv.funUnique PUnit.{1} k k).toModuleIso) (fun g => ?_)
  rcases eq_one_or_generator g with rfl | rfl
  · rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · have h : (SVec.parity k).app (F.obj (fermionLine k)) = -𝟙 _ := by
      rw [← sVecEquivalence_parity, parityMap_odd, Functor.map_neg,
        CategoryTheory.Functor.map_id]
      rfl
    have h₁ := congrArg Action.Hom.hom h
    have h₂ := congrArg Action.Hom.hom (SVec.parity_oddLine k)
    change (Action.ρ (F.obj (fermionLine k)) generator).asHom = -𝟙 _ at h₁
    change (Action.ρ (SVec.oddLine k) generator).asHom = -𝟙 _ at h₂
    rw [h₁, h₂, Preadditive.neg_comp, Category.id_comp,
      Preadditive.comp_neg, Category.comp_id]

theorem sVecEquivalence_odd :
    Nonempty ((sVecEquivalence k).equiv.functor.obj (fermionLine k) ≅ SVec.oddLine k) :=
  ⟨sVecOddIso k⟩

/-- The inverse identifies the sign representation with the degree-one line. -/
theorem sVecEquivalence_symm_odd :
    Nonempty ((sVecEquivalence k).equiv.inverse.obj (SVec.oddLine k) ≅ fermionLine k) := by
  exact ⟨(sVecEquivalence k).equiv.inverse.mapIso (sVecOddIso k).symm ≪≫
    ((sVecEquivalence k).equiv.unitIso.app _).symm⟩

end CatLib.TensorCategory.VecG

end
