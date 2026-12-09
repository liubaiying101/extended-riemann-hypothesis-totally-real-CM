module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP42
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma ell_centralizer_of_im_ne_zero {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0)
    (a b : E) (hb : b ≠ 0) (hx : (⟨a, b⟩ : EllAlg t n) ≠ 0) :
    Subgroup.centralizer {ellToMatGL hirred ⟨a, b⟩ hx} = ellCentSubgroup hirred := by
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, ellCentSubgroup,
    Subgroup.mem_mk]
  constructor
  · intro hg
    have hmat : g.1 * ellToMat t n ⟨a, b⟩ = ellToMat t n ⟨a, b⟩ * g.1 := (congrArg Units.val hg).symm
    have hC : g.1 * ellCompanion t n = ellCompanion t n * g.1 := by
      have hx_mat : ellToMat t n ⟨a, b⟩ = a • (1 : Matrix (Fin 2) (Fin 2) E) + b • ellCompanion t n := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [ellToMat, ellCompanion] <;> ring
      rw [hx_mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at hmat
      have hsmul : b • (g.1 * ellCompanion t n) = b • (ellCompanion t n * g.1) :=
        add_left_cancel hmat
      have hsmul2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) E ↦ b⁻¹ • M) hsmul
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, one_smul] at hsmul2
    obtain ⟨x, hx', hgx⟩ := centralizer_companion g hC
    exact ⟨x, hx', Units.ext hgx⟩
  · rintro ⟨x, hx', rfl⟩
    apply Units.ext
    change ellToMat t n ⟨a, b⟩ * ellToMat t n x = ellToMat t n x * ellToMat t n ⟨a, b⟩
    rw [← ellToMat_mul, ← ellToMat_mul, mul_comm]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
