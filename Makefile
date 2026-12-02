COQFLAGS := -Q theories KernelCert
NTKFILES := \
	theories/NTK/Core.v \
	theories/NTK/Asymptotic.v \
	theories/NTK/Affine.v \
	theories/NTK/JacobianMap.v \
	theories/NTK/Examples.v

QUANTUMFILES := \
	theories/Quantum/Entanglement.v \
	theories/Quantum/Superposition.v \
	theories/Quantum/JacobianKernel.v \
	theories/Quantum/Circuit.v

.PHONY: all kernel ntk quantum clean

ntk: kernel
	@for file in $(NTKFILES); do \
		echo "coqc $(COQFLAGS) $$file"; \
		coqc $(COQFLAGS) $$file || exit $$?; \
	done

kernel:
	coqc $(COQFLAGS) theories/Kernel/Core.v
	coqc $(COQFLAGS) theories/Kernel/Jacobian.v

quantum: kernel
	@for file in $(QUANTUMFILES); do \
		echo "coqc $(COQFLAGS) $$file"; \
		coqc $(COQFLAGS) $$file || exit $$?; \
	done

all: ntk quantum

clean:
	@find theories -type f \( -name '*.vo' -o -name '*.glob' -o -name '*.aux' -o -name '*.vos' -o -name '*.vok' \) -delete
