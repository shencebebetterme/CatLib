/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:36:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SimpleEvaluation
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.TensorCategory.Module.Irreducible
public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Reconstructing finite exact module categories from the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C M N : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [FiniteAbelianCategory k M]
    [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [FiniteAbelianCategory k N]
    {R : Mon C} (a : NaturalAction R M) (b : NaturalAction R N)

include k in
/-- Quotient algebras with equal kernels are isomorphic. -/
theorem iso_of_equal_kernels {H D : Mon C} (f : R ⟶ H) (g : R ⟶ D)
    [Epi f.hom] [Epi g.hom] (l : kernel.ι f.hom ≫ g.hom = 0)
    (r : kernel.ι g.hom ≫ f.hom = 0) : Nonempty (H ≅ D) := by
  let e : H.X ≅ D.X := {
    hom := Abelian.epiDesc f.hom g.hom l
    inv := Abelian.epiDesc g.hom f.hom r
    hom_inv_id := by
      apply (cancel_epi f.hom).mp
      rw [← assoc,Abelian.comp_epiDesc,Abelian.comp_epiDesc,comp_id]
    inv_hom_id := by
      apply (cancel_epi g.hom).mp
      rw [← assoc,Abelian.comp_epiDesc,Abelian.comp_epiDesc,comp_id] }
  have eq : f.hom ≫ e.hom = g.hom := Abelian.comp_epiDesc _ _ _
  let := MultiringCategory.epi_tensorHom k f.hom f.hom
  let : IsMonHom e.hom := {
    one_hom := by rw [← IsMonHom.one_hom f.hom,assoc,eq,IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_epi (f.hom ⊗ₘ f.hom)).mp
      rw [← assoc,← IsMonHom.mul_hom,assoc,eq,
        tensorHom_comp_tensorHom_assoc,eq,IsMonHom.mul_hom] }
  exact ⟨Mon.mkIso' e⟩

open ModuleInternalHom

namespace NaturalAction
omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem kernel_le {m : M} {n : N} {X Y : C}
    (s : a.Below b m n) (h : ModuleInternalHom C m m X) (t : ModuleInternalHom C n n Y) :
    kernel.ι (a.toEnd h).hom ≫ (b.toEnd t).hom = 0 := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  apply t.homEquiv.injective
  rw [b.toEnd_eval]
  refine (s _ _ ?_).trans (homEquiv_zero t).symm
  rw [← a.toEnd_eval h,kernel.condition]
  exact homEquiv_zero h

theorem end_iso (x : a.DetectsZero) (y : b.DetectsZero)
    (d : a.Interpolates) (e : b.Interpolates) (j : SimpleClass N)
    {H : M → M → C} {K : N → N → C}
    (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (t : ∀ m n, ModuleInternalHom C m n (K m n)) :
    ∃ i : SimpleClass M, Nonempty ((h i.rep i.rep).endAlgebra ≅ (t j.rep j.rep).endAlgebra) := by
  obtain ⟨i,p,q⟩ := a.match_simple b x y e j
  let := a.toEnd_epi d i (h i.rep i.rep)
  let := b.toEnd_epi e j (t j.rep j.rep)
  exact ⟨i,iso_of_equal_kernels (k := k) _ _ (a.kernel_le b p _ _) (b.kernel_le a q _ _)⟩

end NaturalAction


/-- The underlying algebra of the adjoint algebra determines a nonzero
exact indecomposable module category up to module equivalence. This
argument needs neither semisimplicity nor a pivotal structure. -/
theorem reconstruct [IsAlgClosed k] [Nonempty (SimpleClass N)]
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (hx : IsIndecomposableModuleCategory k C M) (hy : IsIndecomposableModuleCategory k C N)
    (e : underlying k C M ≅ underlying k C N) :
    Nonempty (ModuleEquivalence C M N) := by
  choose H h using fun m n : M => exists_rep (C := C) k m n
  choose K t using fun m n : N => exists_rep (C := C) k m n
  let u := fun m n => (h m n).some
  let v := fun m n => (t m n).some
  let A := operations k C M
  let B := operations k C N
  let j := Classical.choice (inferInstance : Nonempty (SimpleClass N))
  obtain ⟨i,⟨w⟩⟩ := A.end_iso (B.restrict e.hom) (operations_detect k C M)
    (B.detects_restrict (operations_detect k C N) e) (operations_interpolate ex)
    (B.interpolates_restrict (operations_interpolate ey) e) j u v
  let := preservesFiniteColimits_of_exactAction (u i.rep) ex
  let := preservesFiniteColimits_of_exactAction (v j.rep) ey
  let P := reconstructionOfGenerator (u i.rep)
    (generator_of_reachable k ex (hx.reachable k ex) (Simple.not_isZero i.rep))
  let Q := reconstructionOfGenerator (v j.rep)
    (generator_of_reachable k ey (hy.reachable k ey) (Simple.not_isZero j.rep))
  exact ⟨(P.trans (TwoCategory.rightModulesEquivalence w)).trans Q.inverse⟩

end CatLib.ActionEnd
