/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:07:39 +08:00
-/
import integrations.gln.GradedGenerators

/-! # The graded relations among the projective coordinates -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}

open MvPolynomial

variable {F : Type} [Field F] [Algebra k F]
    (v : Fin (n+1) → F) (hv : ∀ i, v i ≠ 0)
    (hw : ∀ i, w i ≠ 0)

abbrev relPres (k : Type) [Field k] [Algebra k K] (hw : ∀ i, w i ≠ 0) :=
  presentation (k := k) (a := fun _ : Unit => (1:K)) hw

abbrev project (k : Type) [Field k] [Algebra k F] (v : Fin (n+1) → F) :
    (Unit → MvPolynomial (Fin (n+1)) k) →ₗ[k] F :=
  (aeval v).toLinearMap.comp (LinearMap.proj ())

theorem project_coord (i : Fin (n+1)) (x : Unit → MvPolynomial (Fin (n+1)) k) :
    project k v ((relPres k hw).ker.xMul i x) = v i * project k v x := by
  have e : (relPres k hw).ker.xMul i x = fun j => X i * x j := rfl
  rw [e]
  exact (map_mul (aeval v) (X i) (x ())).trans (by rw [aeval_X]; rfl)

def relations (k : Type) [Field k] [Algebra k F] [Algebra k K]
    {v : Fin (n+1) → F} (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) : Pieces k v where
  nz := hv
  part d := ((relPres k hw).ker.grade d).map (project k v)
  advance i d y h := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨_,(relPres k hw).ker.xMul_mem_grade i d x hx,project_coord v hw i x⟩

set_option backward.isDefEq.respectTransparency true in
theorem relations_fg (k : Type) [Field k] [Algebra k K] [Algebra k F] :
    (relations k hv hw).graded.IsFinitelyGeneratedGradedModule := by
  obtain ⟨σ⟩ := GradedModule.Presentation.ker_isFG (relPres k hw)
  refine ⟨⟨σ.J,σ.d₀,⟨(project k v).comp σ.hom.toLinearMap,?_,?_⟩,?_⟩⟩
  · exact fun _ _ h => ⟨_,σ.hom.mem_grade _ _ h,rfl⟩
  · intro i
    apply LinearMap.ext
    intro x
    have e := LinearMap.congr_fun (σ.hom.xMul_comm i) x
    simp only [LinearMap.comp_apply] at e ⊢
    exact (congrArg (project k v) e).trans (project_coord v hw i _)
  · intro d y h
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨u,hu,eu⟩ := σ.surj d x hx
    exact ⟨u,hu,congrArg (project k v) eu⟩

theorem rel_grade (k : Type) [Field k] [Algebra k F] [Algebra k K] {d : ℕ} {x : F} :
    x ∈ (relations k hv hw).part d ↔
    ∃ P : MvPolynomial (Fin (n+1)) k, P.IsHomogeneous d ∧ aeval w P = 0 ∧ aeval v P = x := by
  have eq (P : Unit → MvPolynomial (Fin (n+1)) k) :
      P ∈ (relPres k hw).ker.grade d ↔ (P ()).IsHomogeneous d ∧ aeval w (P ()) = 0 := by
    change ((∀ j ∈ Set.univ, P j ∈ GradedModule.freeGrade k n (d + (0:ℤ))) ∧
      combine k w (fun _ : Unit => (1:K)) P = 0) ↔ _
    simp [GradedModule.freeGrade,mem_homogeneousSubmodule,combine]
    exact fun _ => ⟨fun h => h (), fun h j => by cases j; exact h⟩
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact ⟨P (),(eq P |>.mp hP).1,(eq P |>.mp hP).2,rfl⟩
  rintro ⟨P,hP,e,rfl⟩
  exact ⟨fun _ => P,(eq _).mpr ⟨hP,e⟩,rfl⟩

end CatLib.Frobenius.Gln.Sections
