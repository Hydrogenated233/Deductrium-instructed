@echo off
cd /d "%~dp0"
where node >nul 2>nul
if errorlevel 1 goto python
node "tools\serve.mjs" --open
if errorlevel 1 pause
exit /b
:python
where python >nul 2>nul
if errorlevel 1 goto missing
start "" "http://127.0.0.1:8765/"
python -m http.server 8765 --bind 127.0.0.1 --directory guided
if errorlevel 1 pause
exit /b
:missing
echo This launcher requires Node.js or Python 3.
pause
