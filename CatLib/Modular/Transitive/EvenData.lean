/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:34:09 +08:00
-/
module

public import CatLib.Modular.Transitive.Even
public import CatLib.Modular.Transitive.Dimension
public import CatLib.Modular.Transitive.PrimeLevel

/-! # Complete modular data and based rings of prime transitive categories -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix AddChar
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ


local notation "J" => Fin ((N-2)/2+1)

variable (r)

/-- The even rank-one table, Hopf links and twists at the intrinsic twist level.
The additive character chooses the primitive root and hence the Galois conjugate. -/
structure EvenData where
  prime : Nat.Prime N
  large : 5 ≤ N
  char : AddChar (ZMod N) ℂ
  prim : IsPrimitiveRoot (char 1) N
  label : J ≃ L
  unit : label 0 = u
  fusion : ∀ i j l : J, fusionMultiplicity ℂ (label i).rep (label j).rep (label l).rep =
    SlTwo.evenTable (N-2) i j l
  dim : ∀ i : J, d (label i) = sine char (index N (N-2) i) / sine char 1
  hopf : ∀ i j : J, S (label i) (label j) =
    sine char (index N (N-2) i * index N (N-2) j) / sine char 1
  twist : ∀ i : J, t (label i) = char (1 - index N (N-2) i ^ 2)

variable {r}
namespace Action
variable (h : Action r)
include h

omit h in
theorem dimension_character (i j : L) :
    d i * d j = ∑ l : L, (fusionMultiplicity ℂ i.rep j.rep l.rep:ℂ) * d l := by
  have a := sMatrix_product r (fusionUnitClass ℂ) i j
  simp only [sMatrix_swap r _ (fusionUnitClass ℂ),sMatrix_vacuum_over,
    ribbonDimension_vacuum_over,mul_one] at a
  exact a

theorem even_data_of_prime (pr : Nat.Prime N) : Nonempty (EvenData r) := by
  let := Fact.mk pr
  have big := (h.large_prime pr (dvd_refl _)).1
  let k := N-2
  have hk : 3 ≤ k := by unfold k;omega
  have kp : k+2 = N := by unfold k;omega
  obtain ⟨ψ,x,labs,prim,val,c,n,root,phase,form⟩ := h.frequencies pr
  obtain ⟨e,unit,ex⟩ := labs.alcove kp hk
  let a (i j l : J) := fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep
  let y (i : J) := index N k i
  have dim (i j : J) : d (e i) * d (e j) = ∑ l, (a i j l:ℂ)*d (e l) := by
    rw [dimension_character,← Equiv.sum_comp e]
  have row (i : J) := h.sine_row pr labs prim val root phase form (e i)
    (Units.mk0 _ (index_ne kp i)) (ex i)
  obtain ⟨table,dq⟩ := even_comparison hk kp ψ prim labs.two a (fun i => d (e i)) dim
    (fun i => (row i).1) (h.independent_dimension.comp e e.injective)
  have qval (i : J) : d (e i) = sine ψ (y i) / sine ψ 1 := congrFun dq i
  refine ⟨⟨pr,big,ψ,prim,e,unit,?_,qval,?_,?_⟩⟩
  · intro i j l
    exact congrFun (congrFun (congrFun table i) j) l
  · intro i j
    obtain ⟨σ,sin,s⟩ := (row i).2
    have nz : sine ψ (y i) ≠ 0 := sine_ne prim labs.two (index_ne kp i)
    change S (e i) (e j) = sine ψ (y i * y j) / sine ψ 1
    rw [s,qval,qval,map_div₀,sin,sin,mul_one]
    change sine ψ (y i * y j) / sine ψ (y i) * (sine ψ (y i) / sine ψ 1) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ nz]
  · intro i
    apply inv_injective
    rw [val,ex,← map_neg_eq_inv,neg_sub]

theorem even_data (p : Prime (⊤ : Sub)) : Nonempty (EvenData r) :=
  h.even_data_of_prime (h.prime_level p).1

end Action

end CatLib.Transitive
