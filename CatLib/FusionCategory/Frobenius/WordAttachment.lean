/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:53:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskWordRelations
public import CatLib.FusionCategory.Frobenius.DiskTests

/-! # Evaluating a normalized four-point period without passing to the quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C)


open groupCohomology Boundary Sphere


open ArtinBraid

namespace Spelling
variable {a b d e : Index I} (u u' : Spelling a) (v v' : Spelling b)
    (w w' : Spelling d) (x x' : Spelling e)

def ofSeq {m : ℕ} (z : Fin m → I) : Spelling (idx z) := ⟨z,rfl⟩

def path : GroupOn a.1 :=
  ((content_eq_iff u.seq u'.seq).mp (u.degree.trans u'.degree.symm)).choose

theorem match_path : u'.seq ∘ endpointPerm _ (path u u') = u.seq :=
  ((content_eq_iff u.seq u'.seq).mp (u.degree.trans u'.degree.symm)).choose_spec

def reorder : word F u.seq ≅ word F u'.seq :=
  let := block_isIso F _ _ _ (match_path u u')
  asIso (block F u.seq u'.seq (path u u'))

theorem reorder_out : (reorder F u u').hom ≫ out F u' = out F u := by
  change block F u.seq u'.seq (path u u') ≫ toQuotient F u'.seq ≫ _ = _
  rw [← Category.assoc,block_toQuotient F _ (match_path u u')]
  rfl

def align : four F u v w x ≅ four F u' v' w' x' :=
  ((reorder F u u' ⊗ᵢ reorder F v v') ⊗ᵢ reorder F w w') ⊗ᵢ reorder F x x'

theorem align_out : (align F u u' v v' w w' x x').hom ≫ q4 F u' v' w' x' =
    q4 F u v w x := by
  simp only [align,q4,tensorIso_hom,tensorHom_comp_tensorHom,reorder_out]

end Spelling

namespace Entry
open Spelling
variable {F} {t : BraidingTwist C} {c : I → ℕ} {r : ℕ} {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {f : Ordered r 4 →* G} {a b d e : Index I}
    (L : Entry F t c σ f a b d e) (u : Spelling a) (v : Spelling b)
    (w : Spelling d) (x : Spelling e)

/-- Return the given word tensor to the starting fiber of the attachment. -/
def toFiber : (𝟙_ C ⟶ Spelling.four F u v w x) ≃ₗ[ℂ] V :=
  match L, u, v, w, x with
  | .ofAttachment D, u, v, w, x =>
    (Linear.homCongr ℂ (Iso.refl _) (align F u (ofSeq D.a) v (ofSeq D.b)
      w (ofSeq D.d) x (ofSeq D.e))).trans D.z.symm

theorem evaluate (hr : 0 < r) (N : Four.Normalization (pull (Rep.of σ.dual) f))
    (b' : cocycles₁ (Rep.of σ.dual)) (z : 𝟙_ C ⟶ Spelling.four F u v w x) :
    L.value hr N b' (z ≫ q4 F u v w x) = N.period (restrict b' f) (L.toFiber u v w x z) := by
  cases L with
  | ofAttachment D =>
    let E := align F u (ofSeq D.a) v (ofSeq D.b) w (ofSeq D.d) x (ofSeq D.e)
    have he := D.value_eq hr N b' (D.z.symm (z ≫ E.hom))
    rw [LinearEquiv.apply_symm_apply,Category.assoc] at he
    have eq : E.hom ≫ (fourSystem F D.a D.b D.d D.e).quotient = q4 F u v w x :=
      align_out F u (ofSeq D.a) v (ofSeq D.b) w (ofSeq D.d) x (ofSeq D.e)
    rw [eq] at he
    simp only [toFiber,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,Category.id_comp]
    exact he

end Entry
end CatLib.Frobenius.Disk
