module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportComm
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportOrd
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportSplit
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportTwisted
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportTwistedComm
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportUnit

/-!
# Local orbital-sum support finiteness, commensurability, and unit-discriminant value

Purely local facts for ordinary, non-split twisted, and split twisted orbital sums, plus
`localOrbitalSum_eq_one_of_unit_disc`.
-/

@[expose] public section
noncomputable section
open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
namespace Lib.HilbertGalois.BaseChange
section LocalSupport
variable {F L : Type} [Field F] [NumberField F]

/-- For regular `γ ∈ GL₂(F_u)` and open compact `K ≤ GL₂(F_u)`, `localOrbitalSum` has finite
support and every stabilizer `S_x` is commensurable with `locCompactModCenter γ`. -/
theorem localOrbitalSum_support_finite_and_commensurable {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : GL (Fin 2) (New.LocField u)) :
    let G := GL (Fin 2) (New.LocField u)
    {x : DoubleCoset.Quotient (locCentralizer γ : Set G) ((locCenter u ⊔ K : Subgroup G) : Set G) |
      ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * γ * x.out) ∈
          (K : Set G) * {g₀} * (K : Set G)}.Finite ∧
    ∀ x : G,
      let S_x := locCentralizer γ ⊓ (ConjAct.toConjAct x • (locCenter u ⊔ K))
      0 < (locCompactModCenter γ).relIndex S_x ∧
      0 < S_x.relIndex (locCompactModCenter γ) :=
  ⟨localSupportAux_orbital_support_finite γ hreg K hK_open hK_comp g₀,
    localSupportAux_commensurable γ hreg K hK_open hK_comp⟩

/-- Split-place twisted analogue of `localOrbitalSum_support_finite_and_commensurable`. -/
theorem splitTwistedOrbitalSum_support_finite_and_commensurable {u : New.FinPlace F} {p : ℕ}
    (hp : 0 < p) (δ : Fin p → GL (Fin 2) (New.LocField u))
    (hreg : (splitNorm δ).val.trace ^ 2 ≠ 4 * (splitNorm δ).val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : Fin p → GL (Fin 2) (New.LocField u)) :
    let G := GL (Fin 2) (New.LocField u)
    let ZK : Subgroup (Fin p → G) := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔
      Subgroup.pi Set.univ (fun _ : Fin p ↦ K)
    {x : DoubleCoset.Quotient (splitTwistedCentralizer hp δ : Set (Fin p → G))
        (ZK : Set (Fin p → G)) |
      ∀ i : Fin p, ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            ((x.out⁻¹ * δ * splitShift hp x.out) i) ∈
          (K : Set G) * {g₀ i} * (K : Set G)}.Finite ∧
    ∀ x : Fin p → G,
      let S_x := splitTwistedCentralizer hp δ ⊓ (ConjAct.toConjAct x • ZK)
      0 < (splitTwistedCompactModCenter hp δ).relIndex S_x ∧
      0 < S_x.relIndex (splitTwistedCompactModCenter hp δ) :=
  localSupportAux_splitTwisted_finite_and_commensurable hp δ hreg K hK_open hK_comp g₀

/-- At a spherical place where `γ ∈ GL₂(𝓞_u)` has unit discriminant `v(tr² - 4 det) = 1` and
`ω_u` is unramified, `localOrbitalSum` of `1_{GL₂(𝓞_u)}` equals `1`. -/
theorem localOrbitalSum_eq_one_of_unit_disc {u : New.FinPlace F}
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (γ : GL (Fin 2) (New.LocField u)) (hγ_mem : γ ∈ locMaxCompact u)
    (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) :
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u)
      (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ = 1 :=
  localSupportAux_eq_one_of_unit_disc ω_u hω_unram γ hγ_mem hdisc

variable [Field L] [NumberField L] [Algebra F L]

/-- Non-split twisted analogue of `localOrbitalSum_support_finite_and_commensurable`. -/
theorem localTwistedOrbitalSum_support_finite_and_commensurable {u : New.FinPlace F}
    {w : New.FinPlace L} (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField w)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField w))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField w))))
    (g₀ : GL (Fin 2) (New.LocField w)) :
    let G := GL (Fin 2) (New.LocField w)
    let σ_loc := New.locMap σ.toRingHom hw_fix
    {x : DoubleCoset.Quotient (locTwistedCentralizer σ_loc δ : Set G)
        ((locCenter w ⊔ K : Subgroup G) : Set G) |
      ∃ z : (New.LocField w)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (x.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x.out) ∈
          (K : Set G) * {g₀} * (K : Set G)}.Finite ∧
    ∀ x : G,
      let S_x := locTwistedCentralizer σ_loc δ ⊓ (ConjAct.toConjAct x • (locCenter w ⊔ K))
      0 < (locTwistedCompactModCenter σ_loc δ).relIndex S_x ∧
      0 < S_x.relIndex (locTwistedCompactModCenter σ_loc δ) :=
  ⟨localSupportAux_localTwisted_support_finite hw hp hdeg σ hσ_ord hw_fix γ δ hnorm hreg
      K hK_open hK_comp g₀,
    localSupportAux_localTwisted_commensurable hw hp hdeg σ hσ_ord hw_fix γ δ hnorm hreg
      K hK_open hK_comp⟩

end LocalSupport
end Lib.HilbertGalois.BaseChange
