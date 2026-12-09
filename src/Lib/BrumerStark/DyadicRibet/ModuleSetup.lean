module

public import Lib.BrumerStark.Interface.IndistinguishableRibet
import Lib.BrumerStark.DyadicRibet.ModuleSetupHelper
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# BS2 §7.2: Ribet Input Bundle, Lemma 7.3, Module `N`, and Lemma 7.5

Sets up `RibetInput` for BS2 Theorem 7.1 (`L514–528`), basis adaptation to `v₀` (`M v₀ = 1`),
characteristic-free extension of trace/det to `𝕋[𝒢]` (Lemma 7.3, `L539–543`), the universal
quotient module `N = (M₀ ⊕ 𝕋^{ι \ {v₀}}) / Q` (`L545`), and trace/det congruences mod `I`
(Lemma 7.5, `L570–579`).
-/

@[expose] public section

noncomputable section

open scoped Matrix MonoidAlgebra

namespace Lib.BrumerStark.DyadicRibet

/-- Bundled hypotheses of BS2 Theorem 7.1 (`IndistinguishableRibetProp`, `L514–522`). -/
structure RibetInput where
  𝕋 : Type
  [instCommRing : CommRing 𝕋]
  [instLocal : IsLocalRing 𝕋]
  [instNoetherian : IsNoetherianRing 𝕋]
  [instReduced : IsReduced 𝕋]
  hchar : ∀ n : ℕ, n ≠ 0 → (n : 𝕋) ∈ nonZeroDivisors 𝕋
  I : Ideal 𝕋
  hI : I ≠ ⊤
  𝒢 : Type
  [instGroup : Group 𝒢]
  ρ : 𝒢 →* GL (Fin 2) (FractionRing 𝕋)
  χ : 𝒢 →* 𝕋ˣ
  ψ : 𝒢 →* 𝕋ˣ
  hres : ∀ g : 𝒢, ((χ g : 𝕋ˣ) : 𝕋) - ((ψ g : 𝕋ˣ) : 𝕋) ∈ IsLocalRing.maximalIdeal 𝕋
  htr : ∀ g : 𝒢, ∃ t : 𝕋,
    algebraMap 𝕋 (FractionRing 𝕋) t = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) ∧
      t - (((χ g : 𝕋ˣ) : 𝕋) + ((ψ g : 𝕋ˣ) : 𝕋)) ∈ I
  hdet : ∀ g : 𝒢, ∃ d : 𝕋,
    algebraMap 𝕋 (FractionRing 𝕋) d = (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)).det ∧
      d - ((χ g : 𝕋ˣ) : 𝕋) * ((ψ g : 𝕋ˣ) : 𝕋) ∈ I
  hirr : ∀ w : Fin 2 → FractionRing 𝕋,
    (∀ g : 𝒢, ∃ a : FractionRing 𝕋, (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) *ᵥ w = a • w) → w = 0
  ι : Type
  [instFinite : Finite ι]
  𝒢v : ι → Subgroup 𝒢
  M : ι → GL (Fin 2) (FractionRing 𝕋)
  η : ∀ v : ι, 𝒢v v →* 𝕋ˣ
  ξ : ∀ v : ι, 𝒢v v →* 𝕋ˣ
  hloc : ∀ (v : ι) (σ : 𝒢v v),
    (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 0 0 =
      algebraMap 𝕋 (FractionRing 𝕋) ((η v σ : 𝕋ˣ) : 𝕋) ∧
    (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 0 1 = 0 ∧
    (((M v)⁻¹ * ρ σ * M v : GL (Fin 2) (FractionRing 𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋)) 1 1 =
      algebraMap 𝕋 (FractionRing 𝕋) ((ξ v σ : 𝕋ˣ) : 𝕋)
  hξ : ∀ (v : ι) (σ : 𝒢v v), ((ξ v σ : 𝕋ˣ) : 𝕋) - ((ψ σ : 𝕋ˣ) : 𝕋) ∈ I
  hfin : Module.Finite 𝕋 (Submodule.span 𝕋 (Set.range fun g : 𝒢 ↦
    (ρ g : Matrix (Fin 2) (Fin 2) (FractionRing 𝕋))))
  v₀ : ι

attribute [instance] RibetInput.instCommRing RibetInput.instLocal RibetInput.instNoetherian
  RibetInput.instReduced RibetInput.instGroup RibetInput.instFinite

section BasisAdaptation

variable (S : RibetInput)

/-- Conjugation of `S.ρ` by `S.M S.v₀`, making the local representation at `v₀` lower triangular. -/
def RibetInput.ρAdapted : S.𝒢 →* GL (Fin 2) (FractionRing S.𝕋) where
  toFun g := (S.M S.v₀)⁻¹ * S.ρ g * S.M S.v₀
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

theorem adapted_htr (g : S.𝒢) :
    ∃ t : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) t =
        Matrix.trace (S.ρAdapted g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) ∧
      t - (((S.χ g : S.𝕋ˣ) : S.𝕋) + ((S.ψ g : S.𝕋ˣ) : S.𝕋)) ∈ S.I :=
  ModuleSetupHelper.adapted_htr S.ρ S.χ S.ψ S.htr (S.M S.v₀) g

theorem adapted_hdet (g : S.𝒢) :
    ∃ d : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) d =
        (S.ρAdapted g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)).det ∧
      d - ((S.χ g : S.𝕋ˣ) : S.𝕋) * ((S.ψ g : S.𝕋ˣ) : S.𝕋) ∈ S.I :=
  ModuleSetupHelper.adapted_hdet S.ρ S.χ S.ψ S.hdet (S.M S.v₀) g

theorem adapted_hirr (w : Fin 2 → FractionRing S.𝕋)
    (hw : ∀ g : S.𝒢, ∃ a : FractionRing S.𝕋,
      (S.ρAdapted g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) *ᵥ w = a • w) : w = 0 :=
  ModuleSetupHelper.adapted_hirr S.ρ S.hirr (S.M S.v₀) w hw

theorem adapted_hloc (v : S.ι) (σ : S.𝒢v v) :
    ((((S.M S.v₀)⁻¹ * S.M v)⁻¹ * S.ρAdapted σ * ((S.M S.v₀)⁻¹ * S.M v) :
        GL (Fin 2) (FractionRing S.𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 0 =
      algebraMap S.𝕋 (FractionRing S.𝕋) ((S.η v σ : S.𝕋ˣ) : S.𝕋) ∧
    ((((S.M S.v₀)⁻¹ * S.M v)⁻¹ * S.ρAdapted σ * ((S.M S.v₀)⁻¹ * S.M v) :
        GL (Fin 2) (FractionRing S.𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1 = 0 ∧
    ((((S.M S.v₀)⁻¹ * S.M v)⁻¹ * S.ρAdapted σ * ((S.M S.v₀)⁻¹ * S.M v) :
        GL (Fin 2) (FractionRing S.𝕋)) : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1 =
      algebraMap S.𝕋 (FractionRing S.𝕋) ((S.ξ v σ : S.𝕋ˣ) : S.𝕋) := by
  have h : ((S.M S.v₀)⁻¹ * S.M v)⁻¹ * S.ρAdapted σ * ((S.M S.v₀)⁻¹ * S.M v) =
      (S.M v)⁻¹ * S.ρ σ * S.M v := by
    simp only [RibetInput.ρAdapted, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_rev, inv_inv]
    group
  simpa only [h] using S.hloc v σ

theorem adapted_hfin :
    Module.Finite S.𝕋 (Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦
      (S.ρAdapted g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)))) :=
  ModuleSetupHelper.adapted_hfin S.ρ S.hfin (S.M S.v₀)

/-- The `v₀`-adapted Ribet input with `M v₀ = 1` (BS2 `L547`). -/
def RibetInput.adapted : RibetInput :=
  { S with
    ρ := S.ρAdapted, htr := adapted_htr S, hdet := adapted_hdet S, hirr := adapted_hirr S,
    M := fun v ↦ (S.M S.v₀)⁻¹ * S.M v, hloc := adapted_hloc S, hfin := adapted_hfin S }

theorem RibetInput.adapted_M_v₀ : S.adapted.M S.adapted.v₀ = 1 := inv_mul_cancel (S.M S.v₀)

/-- Transport an `IndistinguishableRibetDatum` from `S.adapted` back to `S`. -/
theorem RibetInput.nonempty_datum_of_adapted
    (h : Nonempty (IndistinguishableRibetDatum S.adapted.𝕋 S.adapted.I S.adapted.ρ
      S.adapted.χ S.adapted.ψ S.adapted.𝒢v S.adapted.v₀)) :
    Nonempty (IndistinguishableRibetDatum S.𝕋 S.I S.ρ S.χ S.ψ S.𝒢v S.v₀) :=
  ModuleSetupHelper.nonempty_datum_of_adapted (S.M S.v₀) (fun _ ↦ rfl) h

end BasisAdaptation

section Lemma73AndModuleN

variable (S : RibetInput)

/-- `2 × 2` characteristic-free identity `det(A + B) = det A + det B + tr A tr B - tr(A B)`. -/
theorem det_add_fin_two {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace :=
  ModuleSetupHelper.det_add_fin_two A B

/-- `𝕋`-algebra extensions of `S.ρ`, `S.χ`, and `S.ψ` to `𝕋[𝒢]`. -/
def rhoAlgHom : MonoidAlgebra S.𝕋 S.𝒢 →ₐ[S.𝕋] Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) :=
  MonoidAlgebra.lift S.𝕋 _ S.𝒢 ((Units.coeHom _).comp S.ρ)
def chiAlgHom : MonoidAlgebra S.𝕋 S.𝒢 →ₐ[S.𝕋] S.𝕋 := MonoidAlgebra.lift S.𝕋 S.𝕋 S.𝒢 ((Units.coeHom S.𝕋).comp S.χ)
def psiAlgHom : MonoidAlgebra S.𝕋 S.𝒢 →ₐ[S.𝕋] S.𝕋 := MonoidAlgebra.lift S.𝕋 S.𝕋 S.𝒢 ((Units.coeHom S.𝕋).comp S.ψ)

/-- **BS2 Lemma 7.3 (`L539–543`)**: characteristic-free extension of (7.1) to `𝕋[𝒢]`. -/
theorem lemma73_trace_det (t : MonoidAlgebra S.𝕋 S.𝒢) :
    (∃ tr : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) tr = (rhoAlgHom S t).trace ∧ tr - (chiAlgHom S t + psiAlgHom S t) ∈ S.I) ∧
    (∃ dt : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) dt = (rhoAlgHom S t).det ∧ dt - chiAlgHom S t * psiAlgHom S t ∈ S.I) :=
  ModuleSetupHelper.lemma73_trace_det S.ρ S.χ S.ψ S.htr S.hdet t

/-- `Δ_χ Δ_ψ ⊆ Δ_ψ` on generators (BS2 `L545`). -/
theorem mul_deltaChi_deltaPsi_mem (g h : S.𝒢) :
    ribetDeltaGen S.ρ S.χ g * ribetDeltaGen S.ρ S.ψ h ∈ ribetDelta S.ρ S.ψ :=
  ModuleSetupHelper.mul_deltaChi_deltaPsi_mem S.ρ S.χ S.ψ g h

/-- The submodule `Δ_χ Δ_ψ ⊆ Δ_ψ`, quotient `M₀ = Δ_ψ / Δ_χ Δ_ψ`, and `N₀ = M₀ × (ι \ {v₀} → 𝕋)`. -/
def deltaChiMulDeltaPsi : Submodule S.𝕋 (ribetDelta S.ρ S.ψ) :=
  Submodule.span S.𝕋 { x | ∃ g h : S.𝒢, (x : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) = ribetDeltaGen S.ρ S.χ g * ribetDeltaGen S.ρ S.ψ h }
abbrev M0 : Type := ribetDelta S.ρ S.ψ ⧸ deltaChiMulDeltaPsi S
abbrev OtherPlace : Type := { v : S.ι // v ≠ S.v₀ }
abbrev N0 : Type := M0 S × (OtherPlace S → S.𝕋)
def kappa0 (g : S.𝒢) : M0 S :=
  (((S.ψ g)⁻¹ : S.𝕋ˣ) : S.𝕋) • Submodule.Quotient.mk ⟨ribetDeltaGen S.ρ S.ψ g, Submodule.subset_span ⟨g, rfl⟩⟩

/-- Local relation submodule `Q ⊆ N₀`, quotient `N = N₀ / Q`, `λ : Δ_ψ → N`, and `y_v ∈ N` (`L545`). -/
def relSubmoduleQ : Submodule S.𝕋 (N0 S) :=
  open Classical in
  Submodule.span S.𝕋
    ({ z | ∃ σ ∈ S.𝒢v S.v₀, z = (kappa0 S σ, 0) } ∪
      { z | ∃ (v : OtherPlace S) (σ : S.𝒢), σ ∈ S.𝒢v v.1 ∧
        z = (kappa0 S σ, -Pi.single (M := fun _ : OtherPlace S ↦ S.𝕋) v
          ((((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1))) })
abbrev NMod : Type := N0 S ⧸ relSubmoduleQ S
def ribetLam : ribetDelta S.ρ S.ψ →ₗ[S.𝕋] NMod S :=
  (relSubmoduleQ S).mkQ.comp ((LinearMap.inl S.𝕋 (M0 S) (OtherPlace S → S.𝕋)).comp
    (deltaChiMulDeltaPsi S).mkQ)
def ribetY (v : S.ι) : NMod S :=
  open Classical in
  if hv : v ≠ S.v₀ then Submodule.Quotient.mk (0, Pi.single ⟨v, hv⟩ (1 : S.𝕋)) else 0

theorem finite_ribetDelta : Module.Finite S.𝕋 (ribetDelta S.ρ S.ψ) :=
  ModuleSetupHelper.finite_ribetDelta S.ρ S.ψ S.hfin

theorem finite_NMod : Module.Finite S.𝕋 (NMod S) := by
  have : Module.Finite S.𝕋 (ribetDelta S.ρ S.ψ) := finite_ribetDelta S
  have : Module.Finite S.𝕋 (M0 S) := Module.Finite.quotient S.𝕋 (deltaChiMulDeltaPsi S)
  have : Module.Finite S.𝕋 (OtherPlace S → S.𝕋) := Module.Finite.pi
  exact Module.Finite.quotient S.𝕋 (relSubmoduleQ S)

private lemma ribetCocycle_lam_eq (g : S.𝒢) :
    ribetCocycle S.ρ S.ψ (ribetLam S) g = (relSubmoduleQ S).mkQ (kappa0 S g, 0) := by
  simp only [ribetCocycle, ribetLam, kappa0, LinearMap.comp_apply, LinearMap.inl_apply,
    Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Prod.smul_mk, smul_zero]

theorem ribetCocycle_mul (g h : S.𝒢) :
    ribetCocycle S.ρ S.ψ (ribetLam S) (g * h) = ribetCocycle S.ρ S.ψ (ribetLam S) g +
      ((S.χ g * (S.ψ g)⁻¹ : S.𝕋ˣ) : S.𝕋) • ribetCocycle S.ρ S.ψ (ribetLam S) h := by
  have hq : Submodule.Quotient.mk (p := deltaChiMulDeltaPsi S)
        ⟨ribetDeltaGen S.ρ S.ψ (g * h), Submodule.subset_span ⟨g * h, rfl⟩⟩ =
      ((S.ψ h : S.𝕋ˣ) : S.𝕋) • Submodule.Quotient.mk
        ⟨ribetDeltaGen S.ρ S.ψ g, Submodule.subset_span ⟨g, rfl⟩⟩ +
      ((S.χ g : S.𝕋ˣ) : S.𝕋) • Submodule.Quotient.mk
        ⟨ribetDeltaGen S.ρ S.ψ h, Submodule.subset_span ⟨h, rfl⟩⟩ := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq]
    have hmem : (⟨ribetDeltaGen S.ρ S.χ g * ribetDeltaGen S.ρ S.ψ h,
        mul_deltaChi_deltaPsi_mem S g h⟩ : ribetDelta S.ρ S.ψ) ∈ deltaChiMulDeltaPsi S :=
      Submodule.subset_span ⟨g, h, rfl⟩
    convert hmem using 1
    ext1; simp only [Submodule.coe_sub, Submodule.coe_add, SetLike.val_smul,
      ModuleSetupHelper.mul_deltaChi_deltaPsi_eq]; abel
  have hk : kappa0 S (g * h) = kappa0 S g +
      ((S.χ g * (S.ψ g)⁻¹ : S.𝕋ˣ) : S.𝕋) • kappa0 S h := by
    simp only [kappa0, map_mul, mul_inv, Units.val_mul, hq, smul_add, smul_smul]
    congr 1
    · rw [← Units.val_mul, ← Units.val_mul]; congr 2; group
    · congr 1; ring
  simp only [ribetCocycle_lam_eq, hk]
  change ((relSubmoduleQ S).mkQ.comp (LinearMap.inl S.𝕋 (M0 S) (OtherPlace S → S.𝕋)))
    (kappa0 S g + ((S.χ g * (S.ψ g)⁻¹ : S.𝕋ˣ) : S.𝕋) • kappa0 S h) = _
  simp only [map_add, map_smul]; rfl

theorem ribetCocycle_v₀ : ∀ σ ∈ S.𝒢v S.v₀, ribetCocycle S.ρ S.ψ (ribetLam S) σ = 0 := by
  intro σ hσ
  rw [ribetCocycle_lam_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨σ, hσ, rfl⟩)

theorem ribetCocycle_local : ∀ v : S.ι, v ≠ S.v₀ → ∀ σ ∈ S.𝒢v v,
    ribetCocycle S.ρ S.ψ (ribetLam S) σ =
      (((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1) • ribetY S v := by
  intro v hv σ hσ
  classical
  rw [ribetCocycle_lam_eq, Submodule.mkQ_apply, ribetY]
  split_ifs
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  have hz : (kappa0 S σ, (0 : OtherPlace S → S.𝕋)) -
      (((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1) •
        (0, Pi.single (⟨v, hv⟩ : OtherPlace S) (1 : S.𝕋)) =
      (kappa0 S σ, -Pi.single (⟨v, hv⟩ : OtherPlace S)
        (((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1)) := by
    ext <;> simp [Pi.single_apply]
  rw [hz]; exact Submodule.subset_span (Or.inr ⟨⟨v, hv⟩, σ, hσ, rfl⟩)

theorem ribet_span_eq_top :
    Submodule.span S.𝕋 (Set.range (ribetCocycle S.ρ S.ψ (ribetLam S)) ∪
      ribetY S '' { v : S.ι | v ≠ S.v₀ }) = ⊤ := by
  let sp := Submodule.span S.𝕋 (Set.range (ribetCocycle S.ρ S.ψ (ribetLam S)) ∪
    ribetY S '' { v : S.ι | v ≠ S.v₀ })
  have hlam : ∀ m₀ : ribetDelta S.ρ S.ψ, ribetLam S m₀ ∈ sp := by
    rintro ⟨m₀, hm₀⟩
    induction hm₀ using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨g, rfl⟩
      have h : ribetLam S ⟨ribetDeltaGen S.ρ S.ψ g, Submodule.subset_span ⟨g, rfl⟩⟩ =
          ((S.ψ g : S.𝕋ˣ) : S.𝕋) • ribetCocycle S.ρ S.ψ (ribetLam S) g := by
        simp only [ribetCocycle, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      rw [h]; exact Submodule.smul_mem sp _ (Submodule.subset_span (Or.inl ⟨g, rfl⟩))
    | zero => exact Submodule.zero_mem sp
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ribetDelta S.ρ S.ψ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]; exact Submodule.add_mem sp ihx ihy
    | smul c x hx ihx =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : ribetDelta S.ρ S.ψ) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul]; exact Submodule.smul_mem sp _ ihx
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨m, f⟩, rfl⟩
  have hm : Submodule.Quotient.mk (p := relSubmoduleQ S) (m, 0) ∈ sp := by
    rcases Submodule.Quotient.mk_surjective _ m with ⟨m₀, rfl⟩; exact hlam m₀
  have hf : Submodule.Quotient.mk (p := relSubmoduleQ S) (0, f) ∈ sp := by
    classical
    have := Fintype.ofFinite (OtherPlace S)
    have hfsum : ((0 : M0 S), f) = ∑ v : OtherPlace S, f v • ((0 : M0 S), Pi.single v (1 : S.𝕋)) := by
      ext w <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hfsum, ← Submodule.mkQ_apply, map_sum]
    refine Submodule.sum_mem sp fun v _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply]
    exact Submodule.smul_mem sp _ (Submodule.subset_span (Or.inr ⟨v.1, v.2, by simp [ribetY, v.2]⟩))
  have hsplit : Submodule.Quotient.mk (p := relSubmoduleQ S) (m, f) =
      Submodule.Quotient.mk (m, 0) + Submodule.Quotient.mk (0, f) := by
    rw [← Submodule.Quotient.mk_add]; simp
  rw [hsplit]; exact Submodule.add_mem sp hm hf

/-- **BS2 Lemma 7.5 (`L570–579`)**: `det(t) ∈ I` for `t ∈ Δ_ψ`, trace congruence for zero-constant-term
noncommutative polynomials, and Type-I / Type-II trace relations mod `I`. -/
theorem lemma75_det (t : ribetDelta S.ρ S.ψ) :
    ∃ d : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) d = t.1.det ∧ d ∈ S.I :=
  ModuleSetupHelper.lemma75_det S.ρ S.χ S.ψ S.htr S.hdet t

theorem lemma75_trace_freeAlgebra {r : ℕ} (g : Fin r → S.𝒢) (f : FreeAlgebra S.𝕋 (Fin r))
    (hf0 : FreeAlgebra.lift S.𝕋 (fun _ : Fin r ↦ (0 : S.𝕋)) f = 0) :
    ∃ t : S.𝕋,
      algebraMap S.𝕋 (FractionRing S.𝕋) t =
        (FreeAlgebra.lift S.𝕋 (fun i ↦ ribetDeltaGen S.ρ S.ψ (g i)) f).trace ∧
      t - FreeAlgebra.lift S.𝕋
        (fun i ↦ ((S.χ (g i) : S.𝕋ˣ) : S.𝕋) - ((S.ψ (g i) : S.𝕋ˣ) : S.𝕋)) f ∈ S.I :=
  ModuleSetupHelper.lemma75_trace_freeAlgebra S.ρ S.χ S.ψ S.htr S.hdet g f hf0

theorem lemma75_typeI {r : ℕ} (g : Fin r → S.𝒢) (ε : Fin r → S.𝕋)
    (hrel : ∑ i, ε i • ribetDeltaGen S.ρ S.ψ (g i) = 0) :
    ∑ i, ε i * (((S.ψ (g i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g i) : S.𝕋ˣ) : S.𝕋)) ∈ S.I := by
  let f : FreeAlgebra S.𝕋 (Fin r) := ∑ i, ε i • FreeAlgebra.ι S.𝕋 i
  have hmem := ModuleSetupHelper.lemma75_freeAlgebra_mem S.ρ S.χ S.ψ S.htr S.hdet g f
    (by simp [f, map_sum, map_smul]) (by simpa [f, map_sum, map_smul] using hrel)
  convert hmem using 1
  simp [f, map_sum, map_smul, smul_eq_mul, mul_sub]

theorem lemma75_typeII {r : ℕ} (g : Fin r → S.𝒢) (i j : Fin r) (δ : Fin r → S.𝕋)
    (hrel : (ribetDeltaGen S.ρ S.ψ (g i) +
        (((S.ψ (g i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g i) : S.𝕋ˣ) : S.𝕋)) •
          (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) *
        ribetDeltaGen S.ρ S.ψ (g j) = ∑ l, δ l • ribetDeltaGen S.ρ S.ψ (g l)) :
    ∑ l, δ l * (((S.ψ (g l) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g l) : S.𝕋ˣ) : S.𝕋)) ∈ S.I := by
  let f : FreeAlgebra S.𝕋 (Fin r) :=
    (FreeAlgebra.ι S.𝕋 i + algebraMap S.𝕋 (FreeAlgebra S.𝕋 (Fin r))
      (((S.ψ (g i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g i) : S.𝕋ˣ) : S.𝕋))) * FreeAlgebra.ι S.𝕋 j -
      ∑ l, δ l • FreeAlgebra.ι S.𝕋 l
  have hmem := ModuleSetupHelper.lemma75_freeAlgebra_mem S.ρ S.χ S.ψ S.htr S.hdet g f
    (by simp [f, map_sub, map_mul, map_add, map_sum, map_smul])
    (by simp [f, map_sub, map_mul, map_add, map_sum, map_smul,
      Algebra.algebraMap_eq_smul_one, ← sub_smul, hrel])
  convert S.I.neg_mem hmem using 1
  simp [f, map_sub, map_mul, map_add, map_sum, map_smul, smul_eq_mul, mul_sub]

end Lemma73AndModuleN

end Lib.BrumerStark.DyadicRibet
