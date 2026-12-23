/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:05:36 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.ExteriorGenerator
public import CatLib.HopfAlgebra.QuasiRep.Embedding
public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension
public import CatLib.TensorCategory.Factorization.Criterion

/-! # Factorization from the coproduct of a finite quasi-Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory MonoidalCategory FiniteModuleRep FiniteFactorization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe u
variable {k B C A : Type u} [Field k] [Ring B] [Ring C] [Ring A]
    [Algebra k B] [Algebra k C] [Algebra k A]
    {R : QuasiBialgebra k B} {T : QuasiBialgebra k C} {Q : QuasiBialgebra k A}
    (f : Q.Hom R) (g : Q.Hom T)
local notation "i" => restrict k f.toAlgHom
local notation "j" => restrict k g.toAlgHom

theorem Hom.restrict_full (hf : Function.Surjective f.toAlgHom) : (i).Full where
  map_surjective {X Y} a := by
    refine ⟨⟨a.hom,?_⟩,hom_ext rfl⟩
    intro b x
    obtain ⟨z,rfl⟩ := hf b
    exact a.comm z x

theorem Hom.restrict_tensor :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := f.restrictMonoidal
    IsTensorFunctor k (i) := by
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := f.restrictMonoidal
  exact { exactSeq := fun _ h => h.map_of_exact _ }

/-- Dual to multiplying the two subschemes in a factorization. -/
def pairMap : A →ₐ[k] B ⊗[k] C :=
  (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp Q.delta

theorem pair_eval (P : FiniteModuleRep k B) (Z : FiniteModuleRep k C) (p : P.V) (z : Z.V) :
    (Q.tensor ((i).obj P) ((j).obj Z)).eval (p ⊗ₜ[k] z) =
      (TensorProduct.map (P.eval p) (Z.eval z)).comp (pairMap f g).toLinearMap := by
  refine LinearMap.ext fun a => ?_
  change (Q.tensor ((i).obj P) ((j).obj Z)).ρ a (p ⊗ₜ[k] z) = _
  rw [tensor_ρ_apply_tmul]
  change _ = TensorProduct.map (P.eval p) (Z.eval z)
    (TensorProduct.map f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap (Q.delta a))
  rw [TensorProduct.map_map]
  rfl

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    (a : QuasiAntipode Q) (ha : Function.Bijective a.S)
    (b : QuasiAntipode R) (hb : Function.Bijective b.S)
    (c : QuasiAntipode T) (hc : Function.Bijective c.S)

/-- If the product map is invertible then ordered tensor product exhibits
the ambient representation category as a Deligne product. -/
theorem deligne_of_pair (bij : Function.Bijective (pairMap f g)) :
    letI := a.finiteTensorCategory ha
    letI := b.finiteTensorCategory hb
    letI := c.finiteTensorCategory hc
    letI := f.restrictMonoidal
    letI := g.restrictMonoidal
    letI := f.restrict_tensor
    letI := g.restrict_tensor
    ∃ D : DeligneTensorProduct.{u,u+1} k (FiniteModuleRep k B) (FiniteModuleRep k C)
        (FiniteModuleRep k A), D.tensor = multiplication k (i) (j) := by
  let := a.finiteTensorCategory ha
  let := b.finiteTensorCategory hb
  let := c.finiteTensorCategory hc
  let := f.restrictMonoidal
  let := g.restrictMonoidal
  let := f.restrict_tensor
  let := g.restrict_tensor
  obtain ⟨P,p,hp⟩ := exists_bijective_eval k B
  obtain ⟨Z,z,hz⟩ := exists_bijective_eval k C
  have e : Function.Bijective ((Q.tensor ((i).obj P) ((j).obj Z)).eval (p ⊗ₜ[k] z)) := by
    rw [pair_eval]
    exact (TensorProduct.map_bijective hp hz).comp bij
  refine ⟨productOfGenerators hp hz (multiplication k (i) (j))
    (LinearEquiv.refl k (P.V ⊗[k] Z.V)) e ?_,rfl⟩
  intro x y
  exact TensorProduct.map_tmul x.hom.hom y.hom.hom p z

include a ha b hb c hc in
theorem exact_of_pair [IsAlgClosed k] (hf : Function.Surjective f.toAlgHom)
    (hg : Function.Surjective g.toAlgHom) (bij : Function.Bijective (pairMap f g)) :
    letI := a.finiteTensorCategory ha
    letI := b.finiteTensorCategory hb
    letI := c.finiteTensorCategory hc
    letI := f.restrictMonoidal
    letI := g.restrictMonoidal
    letI := f.restrict_tensor
    letI := g.restrict_tensor
    Exact (k:=k) (i) (j) := by
  let := a.finiteTensorCategory ha
  let := b.finiteTensorCategory hb
  let := c.finiteTensorCategory hc
  let := f.restrictMonoidal
  let := g.restrictMonoidal
  let := f.restrict_tensor
  let := g.restrict_tensor
  let := f.restrict_full hf
  let := g.restrict_full hg
  obtain ⟨D,d⟩ := deligne_of_pair f g a ha b hb c hc bij
  apply exact_of_product D
  intro X Y
  rw [d]
  exact ⟨Iso.refl _⟩

end CatLib.QuasiBialgebra
