/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:43:46 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.FusionCategory.ModuleSupport
public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing
public import CatLib.FusionRing.Dimension.PositiveModulePerron
public import CatLib.FusionRing.PositiveBasisModules
public import CatLib.FusionRing.BasisEmbedding
public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Finite action tables for semisimple module categories

For a left action of `C` on `M`, use the column convention
`N(X)ₜₛ = dimₖ Hom(t, X ⊙ₗ s)`. The module associator gives
`N(X ⊗ Y) = N(X) * N(Y)`, and the unit gives `N(𝟙) = 1`.
We construct the resulting positive based representation of `K₀(C)`.
Indecomposable module categories then have a common finite list of tables.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§3.4 and
7.3, and Etingof, Nikshych and Ostrik, *On fusion categories*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k]

section Additive
variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
  [Linear k A] [Linear k D] [LocallyFinite k A] [LocallyFinite k D]
  [Fintype (SimpleClass A)]

/-- For an additive functor `F : A ⥤ D` and semisimple `X`, the multiplicity
vector of `F(X)` is the linear combination of those of `F(Sᵢ)` with the
multiplicities of the simples `Sᵢ` in `X` as coefficients. -/
theorem IsFiniteSemisimple.finrank_map_sum {X : A} (ss : IsFiniteSemisimple X)
    (F : A ⥤ D) [F.Additive] (Z : D) :
    Module.finrank k (Z ⟶ F.obj X) =
      ∑ i : SimpleClass A, Module.finrank k (i.rep ⟶ X) * Module.finrank k (Z ⟶ F.obj i.rep) := by
  obtain ⟨n,v,⟨e⟩⟩ := ss.exists_rep_decomposition
  have counts (i : SimpleClass A) : Module.finrank k (i.rep ⟶ X) =
      ∑ j, if i = v j then 1 else 0 := by
    simpa only [Functor.id_obj,simpleClass_hom_finrank] using
      hom_finrank_map_of_decomposition k e (𝟭 A) i.rep
  let d := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
  rw [(Linear.homCongr k (Iso.refl Z) d).finrank_eq,
    (homBiproductLinearEquiv k Z _).finrank_eq,Module.finrank_pi_fintype]
  simp_rw [counts, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Function.comp_apply]

omit [Fintype (SimpleClass A)] in
/-- The multiplicity of a simple in a semisimple object `X` can be computed
from either `Hom(i, X)` or `Hom(X, i)`. -/
theorem IsFiniteSemisimple.finrank_simple_swap {X : A} (h : IsFiniteSemisimple X)
    (i : SimpleClass A) :
    Module.finrank k (i.rep ⟶ X) = Module.finrank k (X ⟶ i.rep) := by
  obtain ⟨n,v,⟨e⟩⟩ := h.exists_rep_decomposition
  rw [((Linear.homCongr k (Iso.refl i.rep) e).trans (homBiproductLinearEquiv k _ _)).finrank_eq,
    ((Linear.homCongr k e (Iso.refl i.rep)).trans (homFromBiproductLinearEquiv k _ _)).finrank_eq,
    Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp only [simpleClass_hom_finrank,eq_comm]

end Additive

variable {C M : Type*} [Category* C] [Category* M]
local notation "L" => SimpleClass M
local notation "I" => SimpleClass C

section Action
variable [MonoidalCategory C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- The integral matrix `N(X)ₜₛ = dimₖ Hom(t, X ⊙ₗ s)` of an acting object. -/
def moduleActionMatrix (X : C) : Matrix L L ℤ :=
  fun t s => Module.finrank k (t.rep ⟶ X ⊙ₗ s.rep)

omit [IsAlgClosed k] in
/-- A linear module equivalence transports every action matrix by its
permutation of simple labels, `N'(X)_(Ft,Fs) = N(X)_(t,s)`. -/
theorem ModuleEquivalence.moduleActionMatrix_map {N : Type*} [Category* N] [Abelian N]
    [Linear k N] [MonoidalLeftAction C N]
    (F : ModuleEquivalence C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k]
    (X : C) (s t : L) :
    moduleActionMatrix k X (SimpleClass.mapEquivalence F.toFunctor t)
      (SimpleClass.mapEquivalence F.toFunctor s) = moduleActionMatrix k X t s := by
  let H := LinearEquiv.ofBijective (F.toFunctor.mapLinearMap k (X := t.rep) (Y := X ⊙ₗ s.rep))
    ⟨F.toFunctor.map_injective,F.toFunctor.map_surjective⟩
  let e := (actionLeft N X).mapIso (SimpleClass.mapRepIso F.toFunctor s) ≪≫
    Functor.LeftLinear.μₗIso F.toFunctor X s.rep
  exact congrArg Nat.cast ((Linear.homCongr k (SimpleClass.mapRepIso F.toFunctor t) e).finrank_eq.trans
    H.finrank_eq.symm)

end Action

section Representation
variable [MultifusionCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

/-- Decompose the acting object to obtain `N(X) = ∑ᵢ [X : i] N(i)`. -/
theorem moduleActionMatrix_expand [Fintype I] (X : C) :
    moduleActionMatrix (M := M) k X =
      ∑ i : I, (Module.finrank k (i.rep ⟶ X) : ℤ) • moduleActionMatrix (M := M) k i.rep := by
  ext t s
  simp only [moduleActionMatrix,Matrix.sum_apply,Matrix.smul_apply,zsmul_eq_mul,Int.cast_id]
  let : (actionRight C s.rep).Additive := Functor.additive_of_preserves_binary_products _
  have h := (IsMultifusionCategory.semisimple (k := k) X).finrank_map_sum k
    (actionRight C s.rep) t.rep
  have z := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_sum,Nat.cast_mul] at z
  exact z

variable [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
/-- The associativity constraint of the module category yields `N(X ⊗ Y) = N(X) N(Y)`. -/
theorem moduleActionMatrix_tensor (X Y : C) :
    moduleActionMatrix (M := M) k (X ⊗ Y) =
      moduleActionMatrix (M := M) k X * moduleActionMatrix (M := M) k Y := by
  ext t s
  simp only [moduleActionMatrix,Matrix.mul_apply]
  rw [(Linear.homCongr k (Iso.refl t.rep) (αₗ X Y s.rep)).finrank_eq]
  have h := (ss (Y ⊙ₗ s.rep)).finrank_map_sum k (actionLeft M X) t.rep
  simp only [Nat.mul_comm (Module.finrank k (_ ⟶ Y ⊙ₗ s.rep))] at h
  have z := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_sum,Nat.cast_mul] at z
  exact z

omit [Fintype (SimpleClass M)] in
/-- The unit constraint gives `N(𝟙) = 1` on the module simples. -/
theorem moduleActionMatrix_unit : moduleActionMatrix (M := M) k (𝟙_ C) = 1 := by
  ext t s
  simp only [moduleActionMatrix,(Linear.homCongr k (Iso.refl t.rep) (λₗ[C] s.rep)).finrank_eq,
    simpleClass_hom_finrank,Matrix.one_apply]
  split <;> simp

variable [Fintype (SimpleClass C)]

/-- The integral representation `K₀(C) → Mat(Irr(M), ℤ)` of a semisimple action. -/
def moduleActionRepresentation : GrothendieckRing C →+* Matrix L L ℤ :=
  GrothendieckRing.lift (moduleActionMatrix (C := C) (M := M) k)
    (fun e => by
      ext t s
      exact congrArg Nat.cast (Linear.homCongr k (Iso.refl t.rep) ((actionRight C s.rep).mapIso e)).finrank_eq)
    (fun S h => by
      let (i : I) : Projective i.rep := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
      rw [moduleActionMatrix_expand k S.X₂,moduleActionMatrix_expand k S.X₁,
        moduleActionMatrix_expand k S.X₃]
      simp only [finrank_projectiveHom_shortExact k _ S h,
        Nat.cast_add, add_smul, Finset.sum_add_distrib])
    (moduleActionMatrix_tensor k ss) (moduleActionMatrix_unit k)

@[simp] theorem moduleActionRepresentation_of (X : C) :
    moduleActionRepresentation k ss (GrothendieckRing.of X) = moduleActionMatrix (M := M) k X :=
  GrothendieckRing.lift_of ..

omit [Fintype (SimpleClass M)] [Fintype (SimpleClass C)] in
include ss in
/-- Rigidity gives `N(Xᘁ) = N(X)ᵀ` by moving the action across a Hom space. -/
theorem moduleActionMatrix_rightDual (X : C) :
    moduleActionMatrix (M := M) k (Xᘁ) = (moduleActionMatrix (M := M) k X).transpose := by
  ext t s
  exact congrArg Nat.cast (((ss ((Xᘁ) ⊙ₗ s.rep)).finrank_simple_swap k t).trans
    (LinearAdjunction.homEquiv k (actionDualAdjunction M X (Xᘁ)) s.rep t.rep).finrank_eq.symm)

end Representation

variable [MultifusionCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)
    [Fintype (SimpleClass C)]

namespace Categorification

variable {ι A : Type*} [Ring A] {B : BasedRingData ι A}
variable (Q : Categorification B k C)

omit [Fintype (SimpleClass C)] in
/-- A categorification identifies the specified duality with right duality in `C`. -/
theorem indices_dual (i : ι) : Q.indices (B.dual i) = fusionDualClass k (Q.indices i) := by
  let := AdmitsMultitensor.ofExisting k C
  exact (Q.indices_dualClass k i).trans (SimpleClass.dual_eq_fusionDualClass k _)

/-- The action of a prescribed based ring `A ≃ K₀(C)` on the free abelian
group with basis `Irr(M)`. This structure is local to the choice of action. -/
abbrev actionOnSimples : Module A (L → ℤ) :=
  Module.compHom (L → ℤ) (Matrix.toLinAlgEquiv'.toRingHom.comp
    ((moduleActionRepresentation k ss).comp Q.ringEquiv.toRingHom))

/-- The coefficient of the basis vector `t` in `i • s` counts the actual
multiplicity of `t` in `Q(i) ⊙ₗ s`. -/
theorem actionOnSimples_entry (i : ι) (s t : L) :
    letI := actionOnSimples k ss Q
    (Pi.basisFun ℤ L).repr (B.basis i • Pi.basisFun ℤ L s) t =
      moduleActionMatrix k (Q.indices i).rep t s := by
  let := actionOnSimples k ss Q
  rw [Pi.basisFun_repr, Pi.basisFun_apply]
  change Matrix.toLinAlgEquiv' (moduleActionRepresentation k ss (Q.ringEquiv (B.basis i)))
    (Pi.single s 1) t = _
  rw [Q.on_basis, moduleActionRepresentation_of, Matrix.toLinAlgEquiv'_apply,
    Matrix.mulVec_single_one]
  rfl

/-- The standard basis of `ℤ^Irr(M)` is positive for the specified ring action. -/
def positiveActionBasis :
    letI := actionOnSimples k ss Q
    PositiveModuleBasis B.toPositiveBasis L (L → ℤ) := by
  letI := actionOnSimples k ss Q
  refine ⟨Pi.basisFun ℤ L,fun i s t => ?_⟩
  rw [actionOnSimples_entry k ss Q]
  exact Int.natCast_nonneg _

/-- The positive action is a based module, with the algebraic anti-involution
acting by matrix transposition on all virtual objects. -/
theorem positiveActionBasis_isBased :
    letI := actionOnSimples k ss Q
    PositiveModuleBasis.IsBased (B := B) (positiveActionBasis k ss Q) := by
  let := actionOnSimples k ss Q
  intro a s t
  let v := Pi.basisFun ℤ L
  let left : A →+ ℤ := {
    toFun x := v.repr ((B.anti x).unop • v s) t
    map_zero' := by simp
    map_add' x y := by simp [add_smul] }
  let right : A →+ ℤ := {
    toFun x := v.repr (x • v t) s
    map_zero' := by simp
    map_add' x y := by simp [add_smul] }
  have eq : left.toIntLinearMap = right.toIntLinearMap := by
    apply B.basis.ext
    intro i
    change (Pi.basisFun ℤ L).repr ((B.anti (B.basis i)).unop • Pi.basisFun ℤ L s) t =
      (Pi.basisFun ℤ L).repr (B.basis i • Pi.basisFun ℤ L t) s
    rw [B.anti_basis,actionOnSimples_entry k ss Q,actionOnSimples_entry k ss Q,indices_dual k Q]
    let X := (Q.indices i).rep
    let e := @SimpleClass.repOfIso _ _ _ (Xᘁ) (simple_rightDual k X)
    have d : moduleActionMatrix (M := M) k (fusionDualClass k (Q.indices i)).rep =
        moduleActionMatrix (M := M) k (Xᘁ) := by
      rw [← moduleActionRepresentation_of k ss,← moduleActionRepresentation_of k ss]
      exact congrArg (moduleActionRepresentation k ss) (GrothendieckRing.of_iso e)
    rw [d,moduleActionMatrix_rightDual k ss]
    rfl
  exact LinearMap.congr_fun eq a

/-- A set of simples is stable under the based action exactly when it is
closed under summands of all translates `X ⊙ₗ s` in the module category. -/
theorem stable_iff (S : Set L) :
    letI := actionOnSimples k ss Q
    (positiveActionBasis k ss Q).IsStable S ↔ IsStableSimpleSupport (C := C) S := by
  let := actionOnSimples k ss Q
  constructor
  · intro h s hs X n v he j
    obtain ⟨e⟩ := he
    by_contra miss
    have vanish (i : I) : moduleActionMatrix k i.rep (v j) s = 0 := by
      obtain ⟨a,rfl⟩ := Q.indices.surjective i
      by_contra nz
      apply miss
      apply h a s hs
      exact (actionOnSimples_entry k ss Q a s (v j)).trans_ne nz
    have zero := congrArg (fun P : Matrix L L ℤ => P (v j) s)
      (moduleActionMatrix_expand (M := M) k X)
    simp only [Matrix.sum_apply,Matrix.smul_apply,vanish,smul_zero,Finset.sum_const_zero] at zero
    have pos : 0 < Module.finrank k ((v j).rep ⟶ X ⊙ₗ s.rep) := by
      rw [SimpleClass.finrank_hom_of_decomposition k v e, simpleClass_hom_finrank,
        ite_eq_left rfl,mul_one]
      exact Fintype.card_pos_iff.mpr ⟨j,rfl⟩
    exact (Nat.cast_ne_zero.mpr pos.ne' : (Module.finrank k ((v j).rep ⟶ X ⊙ₗ s.rep) : ℤ) ≠ 0) zero
  · intro h i s hs t edge
    have nz : moduleActionMatrix k (Q.indices i).rep t s ≠ 0 :=
      (actionOnSimples_entry k ss Q i s t).symm.trans_ne edge
    have pos : 0 < Module.finrank k (t.rep ⟶ (Q.indices i).rep ⊙ₗ s.rep) :=
      Nat.pos_of_ne_zero fun eq => nz (congrArg Nat.cast eq)
    obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
    exact h.of_nonzero ss hs _ f nf

/-- Irreducibility in the positive basis is precisely indecomposability
of the original semisimple action. -/
theorem irreducible_iff :
    letI := actionOnSimples k ss Q
    (positiveActionBasis k ss Q).IsIrreducible ↔
      IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  let := actionOnSimples k ss Q
  constructor
  · intro h S hs stable t
    rw [h S hs ((stable_iff k ss Q S).mpr stable)]
    exact Set.mem_univ _
  · intro h S hs stable
    exact Set.eq_univ_of_forall (h S hs ((stable_iff k ss Q S).mp stable))

omit [Fintype (SimpleClass M)] [Fintype (SimpleClass C)] in
/-- One finite type of action tables covers *every* categorification `Q` of
the fixed based ring `B` and every indecomposable semisimple action on `M`.
The numbering `e` identifies the module simples with its column labels. -/
theorem exists_bounded_module_table [Fintype ι]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (semisimple : ∀ m : M, IsFiniteSemisimple m) :
    ∃ T : PositiveModuleBasis.BoundedActionTable B.toPositiveBasis, ∃ e : L ≃ Fin T.1.val,
      ∀ i (s t : L), Module.finrank k (t.rep ⟶ (Q.indices i).rep ⊙ₗ s.rep) =
        (T.2 i (e t) (e s)).val := by
  let := Fintype.ofEquiv ι Q.indices
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : Finite L := by
    cases isEmpty_or_nonempty L with
    | inl h => exact inferInstance
    | inr h => exact irr.finite_simples semisimple (IsMultifusionCategory.semisimple (k := k))
  let := Fintype.ofFinite L
  let := actionOnSimples k semisimple Q
  obtain ⟨T,e,h⟩ := (positiveActionBasis k semisimple Q).exists_bounded_action_table
    ((irreducible_iff k semisimple Q).mpr irr)
  refine ⟨T,e,fun i s t => ?_⟩
  exact Int.ofNat_inj.mp ((actionOnSimples_entry k semisimple Q i s t).symm.trans (h i s t))

end Categorification
end CatLib
