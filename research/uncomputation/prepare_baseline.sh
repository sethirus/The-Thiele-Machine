#!/usr/bin/env bash
# Keep the historical compiler and its dependencies out of the book interpreter.
set -euo pipefail
lab=${1:?supply an empty temporary directory}
git init -q "$lab/Unqomp"
git -C "$lab/Unqomp" fetch --depth=1 https://github.com/eth-sri/Unqomp.git 9d7e885af1ebfdeab7e8059d13149aadeed8a6d6
uv venv --python 3.8.20 "$lab/py38"
baseline="$lab/py38/bin/python"
uv pip install --python "$baseline" pip==24.0 setuptools==57.5.0 wheel==0.41.3
"$baseline" -m pip install --disable-pip-version-check --no-input \
    --cert /etc/ssl/certs/ca-certificates.crt \
    numpy==1.19.1 networkx==2.5 decorator==4.4.2 qiskit-terra==0.15.2
