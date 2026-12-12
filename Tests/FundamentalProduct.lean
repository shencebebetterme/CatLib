import CatLib.TQFT.FundamentalProduct

/-! # Product calculations for the torus and product loops -/

noncomputable section
open CatLib.TQFT

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

example (x : AddCircle p) (y : AddCircle q) :
    FundamentalGroup (AddCircle p × AddCircle q) (x, y) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (fundamentalCircleProd x y).trans
    (MulEquiv.prodCongr (AddCircle.windingNumberIso x) (MulEquiv.refl _))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example (e : X ≃ₜ Y) (x : X) (γ : FundamentalGroup X x) :
    fundamentalHomeomorph e x γ = FundamentalGroup.map (e : C(X, Y)) x γ := by simp

example (x : X) (y : ℝ) (γ : Path x x) (n : ℤ) :
    (fundamentalCircleProd x (y : AddCircle p)
      (.of (.mk (γ.prod (AddCircle.zsmulLoop p y n))))).2.toAdd = n := by
  rw [fundamentalCircleProd_windingNumber]
  exact AddCircle.windingNumber_zsmulLoop (p := p) y n

example (z : Fin 3 → AddCircle p) :
    FundamentalGroup (Fin 3 → AddCircle p) z ≃* (Fin 3 → Multiplicative ℤ) :=
  fundamentalTorus z

#print axioms fundamentalPi
#print axioms fundamentalTorus
#print axioms fundamentalHomotopyEquiv
#print axioms fundamentalHomeomorph
#print axioms fundamentalHomeomorph_apply
#print axioms fundamentalProd
#print axioms fundamentalProd_apply
#print axioms fundamentalCircleProd
#print axioms fundamentalCircleProd_windingNumber
