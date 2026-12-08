import HGM.Lorentzian.PoincareCertificates.DataVecs
import HGM.Lorentzian.PoincareCertificates.DataMats
import HGM.Lorentzian.PoincareCertificates.DataIndex

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

set_option maxRecDepth 4000 in
theorem facets_04_ok : checkFacetsRange J_SMat S_SMat JS_SMat p_SVec fp_SVec xi_SVec allMatsTree ptTree rTree rfTree negPpairTree normTree invTree 732 183 = true := by decide +kernel

set_option maxRecDepth 4000 in
theorem rankBij_ok : checkBijectionRange 1093 rankTree orderTree 0 1093 = true := by decide +kernel
theorem x_at_2_ok : (match allMatsTree.get 2 with | some M => M.eqv X_SMat | none => false) = true := by decide +kernel

end HGM.Lorentzian.PoincareCertificates
