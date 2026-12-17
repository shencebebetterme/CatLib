/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:55:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteTrace
public import CatLib.FusionCategory.Frobenius.ClearComparison
public import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Testing local exactness on finite points

The left scalar alone suffices for clearing a lift of a map out of
a free bimodule with finite middle object. Thus the auxiliary complex
may be tested after localizing ordinary modules of finite points.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem lift_of_localized_exact {R L M N : Type*} [CommRing R] [AddCommGroup L]
    [AddCommGroup M] [AddCommGroup N] [Module R L] [Module R M] [Module R N]
    (S : Submonoid R) (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (h : Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g))
    (x : M) (hx : g x = 0) : ∃ (s : S) (y : L), f y = s.val • x := by
  obtain ⟨y,hy⟩ := (h (LocalizedModule.mk x 1)).mp (by
    rw [LocalizedModule.map_mk, hx, LocalizedModule.zero_mk])
  induction y using LocalizedModule.induction_on with
  | h y s =>
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hy
    obtain ⟨t,ht⟩ := hy
    rw [one_smul] at ht
    refine ⟨t*s,t.val • y,?_⟩
    rw [map_smul, Submonoid.coe_mul, mul_smul]
    exact ht

namespace BraidCoinvariants.IndAlgebra
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian

def pointModule (M : D) (U : C) : ModuleCat R :=
  letI := Module.compHom ((J).obj U ⟶ M.X) (leftRep X M).toRingHom
  ModuleCat.of _ ((J).obj U ⟶ M.X)

variable {A M N : Bimod (Mon.mk (total X)) (Mon.mk (total X))}

def pointMap (U : C) (f : M ⟶ N) :
    LinearMap («R» := R) (S := R) (RingHom.id R)
      (pointModule X M U) (pointModule X N U) where
  toFun x := (show (J).obj U ⟶ M.X from x) ≫ f.hom
  map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
  map_smul' r x := by
    change ((show (J).obj U ⟶ M.X from x) ≫ Invariant.left B M (scalarPoint X r)) ≫ f.hom =
      ((show (J).obj U ⟶ M.X from x) ≫ f.hom) ≫ Invariant.left B N (scalarPoint X r)
    rw [Category.assoc, Invariant.left_natural, Category.assoc]

variable (S : Submonoid (InvariantAlgebra X))

def denominators (s : S) : 𝟭 D ⟶ 𝟭 D where
  app M := leftScalar X M s.val
  naturality _ _ f := (leftScalar_natural X f s.val).symm

theorem denominators_one (M : D) : (denominators X S 1).app M = 𝟙 M :=
  leftScalar_one X M

theorem denominators_mul (s t : S) (M : D) :
    (denominators X S (s*t)).app M =
      (denominators X S s).app M ≫ (denominators X S t).app M := by
  change leftScalar X M (s.val*t.val) = leftScalar X M s.val ≫ leftScalar X M t.val
  rw [mul_comm, leftScalar_mul]

def ExactAtPoints (f : A ⟶ M) (g : M ⟶ N) : Prop :=
  ∀ U : C, Function.Exact (LocalizedModule.map S (pointMap X U f))
    (LocalizedModule.map S (pointMap X U g))

theorem lift_point (f : A ⟶ M) (g : M ⟶ N) (h : ExactAtPoints X S f g)
    (U : C) (x : freeBimod B ((J).obj U) ⟶ M) (hx : x ≫ g = 0) :
    ∃ (s : S) (y : freeBimod B ((J).obj U) ⟶ A), y ≫ f = x ≫ (denominators X S s).app M := by
  have e := congrArg (freeBimodHomEquiv B ((J).obj U) N) hx
  rw [freeBimodHomEquiv_natural] at e
  have hz : pointMap X U g (freeBimodHomEquiv B ((J).obj U) M x) = 0 := by
    refine e.trans ?_
    exact comp_zero (f := freeBimodUnit B ((J).obj U)) (Z := N.X)
  obtain ⟨s,z,hz⟩ := lift_of_localized_exact S (pointMap X U f) (pointMap X U g) (h U) _ hz
  obtain ⟨y,hy⟩ := (freeBimodHomEquiv B ((J).obj U) A).surjective z
  refine ⟨s,y,(freeBimodHomEquiv B ((J).obj U) M).injective ?_⟩
  rw [freeBimodHomEquiv_natural, freeBimodHomEquiv_natural, hy]
  exact hz

/-- Local exactness on finite points supplies every lift required
in the denominator argument for the second resolution. -/
theorem localExactFor_of_points (P : ProjectiveResolution M)
    (hp : ∀ n : ℕ, ∃ V : C, P.complex.X n = freeBimod B ((J).obj V))
    (G : ChainComplex D ℕ) (ε : G.X 0 ⟶ A)
    (h₀ : ExactAtPoints X S (G.d 1 0) ε)
    (hs : ∀ n : ℕ, ExactAtPoints X S (G.d (n+2) (n+1)) (G.d (n+1) n)) :
    LocalExactFor (denominators X S) P G ε where
  zero := by
    obtain ⟨V,hV⟩ := hp 1
    rw [hV]
    exact lift_point X S _ _ h₀ V
  succ i := by
    obtain ⟨V,hV⟩ := hp (i+2)
    rw [hV]
    exact lift_point X S _ _ (hs i) V

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
